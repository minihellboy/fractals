// Reading mechanics shared by every topic of the book.
export const $ = (s, root = document) => root.querySelector(s);
export const $$ = (s, root = document) => [...root.querySelectorAll(s)];
export const fmt = n => new Intl.NumberFormat('en').format(n);
export const sub = s => String(s).replace(/[0-9]/g, d => '₀₁₂₃₄₅₆₇₈₉'[d]);
export const reducedMotion = window.matchMedia('(prefers-reduced-motion: reduce)').matches;
export const canHover = window.matchMedia('(hover: hover)').matches;
export const sceneOf = step => JSON.parse(step.dataset.scene || '{}');

// One palette for canvases, SVG figures and exported images.
export const PAPER = '#fffefa', BLUE = '#315eb4', RED = '#b44436', OCHRE = '#a14c23';
// Categorical hues: slot 0 is the book's blue, the rest are told apart from it and from each other.
export const hues = [[49, 94, 180], [184, 120, 44], [43, 124, 108], [138, 79, 140], [170, 68, 92], [122, 126, 38], [42, 114, 146], [106, 87, 168]];
export const rgb = c => `rgb(${c.join(',')})`;

let toastTimer;
export function notify(message) {
  $('#toast').textContent = message; $('#toast').classList.add('visible');
  clearTimeout(toastTimer); toastTimer = setTimeout(() => $('#toast').classList.remove('visible'), 4200);
}

// Chapter ticks in the top bar, in-page links, and which passage is being read.
// `passages` are the elements whose position decides where the reader is; onChange(passage, previous)
// fires as soon as the reader moves from one to the next.
export function trackReading(passages, onChange = () => {}) {
  const chapters = $$('.chapter'), plate = $('#plate'), masthead = $('.masthead');
  const stacked = window.matchMedia('(max-width: 900px)');
  let active = null, ticking = false;
  // A passage takes over once its heading reaches the upper part of the visible text. The line never
  // depends on the plate's current height, so a scene that resizes the plate cannot retrigger itself.
  const readingLine = () => {
    if (plate && stacked.matches) return window.innerHeight * .78;
    const top = masthead.offsetHeight;
    return top + Math.min((window.innerHeight - top) * .34, 280);
  };
  const locate = () => {
    const line = readingLine(); let current = passages[0];
    for (const s of passages) if (s.getBoundingClientRect().top <= line) current = s;
    if (window.innerHeight + window.scrollY >= document.documentElement.scrollHeight - 2) current = passages.at(-1);
    return current;
  };
  const renderProgress = () => {
    const chapter = active?.closest('.chapter'), index = chapters.indexOf(chapter);
    $$('#progress-ticks li').forEach((li, i) => { li.classList.toggle('current', i === index); li.classList.toggle('done', i < index); li.firstElementChild.toggleAttribute('aria-current', i === index); });
    $('#progress-label').innerHTML = chapter ? `<b>${chapter.classList.contains('coda') ? '∞' : index + 1}</b>${chapter.dataset.short}` : '';
  };
  const check = () => {
    document.documentElement.style.setProperty('--stick', `${Math.round(plate && stacked.matches ? plate.getBoundingClientRect().bottom : masthead.offsetHeight)}px`);
    const here = locate(); if (here === active) return;
    const previous = active; active = here;
    passages.forEach(s => s.classList.toggle('is-active', s === here)); renderProgress(); onChange(here, previous);
  };
  const track = () => { if (ticking) return; ticking = true; requestAnimationFrame(() => { ticking = false; check(); }); };
  $('#progress-ticks').innerHTML = chapters.map((c, i) => `<li><a href="#${c.id}" title="${c.dataset.short}"><i></i><span class="sr-only">${c.classList.contains('coda') ? '' : `Chapter ${i + 1}: `}${c.dataset.short}</span></a></li>`).join('');
  // In-page links scroll without replacing the address bar, which may hold the current world.
  document.addEventListener('click', e => {
    const link = e.target.closest('a[href^="#"]'); if (!link) return;
    const target = document.getElementById(link.getAttribute('href').slice(1)); if (!target) return;
    e.preventDefault(); target.scrollIntoView({behavior: reducedMotion ? 'instant' : 'smooth', block: 'start'});
  });
  window.addEventListener('scroll', track, {passive: true}); window.addEventListener('resize', track);
  // On a narrow screen the topic bar scrolls sideways: start it at the current topic.
  // The label of a part of the book stays with the first topic after it. Widths change when the fonts arrive.
  const topics = $('.topics'), here = $('.topics [aria-current]');
  const showTopic = () => { const first = here.previousElementSibling?.classList.contains('topics-part') ? here.previousElementSibling : here; topics.scrollLeft = first.offsetLeft - topics.offsetLeft - 16; };
  if (topics && here) { showTopic(); document.fonts?.ready.then(showTopic); }
  check();
  return {get active() { return active; }, refresh: track};
}

// A reading column beside one live plate. Each .step carries a scene in data-scene, and the passage
// being read decides what the plate shows, with three courtesies:
//   · the plate changes only once the reader settles on a passage, not while they scroll past it;
//   · a world the reader built themselves is never replaced without being asked;
//   · "keep" passages (a lab) leave the plate alone and give back what was built there.
// The topic supplies
//   apply(scene)     show a scripted scene
//   capture()        a snapshot of the current world        restore(snapshot)  put one back
//   isOwn()          true while the reader's own system is on the plate
//   keep(scene)      optional: called on entering a keep passage with nothing to give back
// With quiet: true nothing is applied until the reader's first input: a link that carries a world
// opens on that world, and the browser restoring a scroll position must not replace it.
export function createReading({apply, capture, restore, isOwn = () => false, keep = () => {}, quiet = false}) {
  const frame = $('.canvas-frame'), plate = $('#plate'), followButton = $('#follow');
  const resume = Object.assign(document.createElement('button'), {id: 'resume', className: 'tool-button resume', hidden: true, textContent: '▸ Show this passage', title: 'Replace what the figure shows with the picture for the passage you are reading'});
  $('.plate-head').insertBefore(resume, $('#plate-more'));
  let shown = null, owner = 'scene', stash = null, follow = true, armed = !quiet, told = false, timer = 0, started = false, tracker = null;
  const scripted = step => step && !sceneOf(step).keep;
  const pulse = () => { frame.classList.remove('is-settling'); void frame.offsetWidth; frame.classList.add('is-settling'); };
  const sync = () => {
    const active = tracker?.active;
    resume.hidden = !(scripted(active) && shown !== active);
    plate.classList.toggle('is-held', !resume.hidden && follow);
  };
  // Put a scripted passage on the plate. Whatever the reader built is set aside for the lab first.
  const show = step => {
    if (owner === 'keep' || isOwn()) stash = capture();
    pulse(); apply(sceneOf(step)); owner = 'scene'; shown = step; sync();
  };
  const arrive = step => {
    if (!armed || !follow) return sync();
    const scene = sceneOf(step);
    if (scene.keep) {
      if (owner !== 'keep') { if (stash) { pulse(); restore(stash); stash = null; } else keep(scene); owner = 'keep'; }
      shown = step;
    } else if (isOwn()) {
      if (!told) { told = true; notify('Your own system stays in view while you read. “Show this passage” brings the picture of the text back.'); }
    } else show(step);
    sync();
  };
  tracker = trackReading($$('.step'), step => {
    clearTimeout(timer); sync();
    // The first passage is shown at once; later ones wait until the reader stops on them.
    if (!started) arrive(step); else timer = setTimeout(() => arrive(step), 240);
  });
  started = true; sync();
  resume.addEventListener('click', () => { armed = true; if (scripted(tracker.active)) show(tracker.active); });
  followButton.addEventListener('click', () => {
    follow = !follow; followButton.setAttribute('aria-pressed', follow);
    followButton.textContent = follow ? 'Follows the text' : 'Stays as it is';
    if (follow && armed && scripted(tracker.active) && !isOwn() && shown !== tracker.active) show(tracker.active);
    sync();
  });
  $('#plate-more').addEventListener('click', () => { const open = plate.classList.toggle('is-open'); $('#plate-more').setAttribute('aria-expanded', open); $('#plate-more').textContent = open ? 'Close' : 'Controls'; tracker.refresh(); });
  if (!armed) for (const type of ['wheel', 'touchstart', 'pointerdown', 'keydown']) window.addEventListener(type, () => { armed = true; }, {once: true, passive: true});
  return {get active() { return tracker.active; }, get following() { return follow; }, show: () => scripted(tracker.active) && show(tracker.active)};
}
