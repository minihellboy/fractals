// Apply the stored preference before paint. System mode also tracks changes while reading.
(() => {
  const root = document.documentElement;
  const system = matchMedia('(prefers-color-scheme: dark)');
  const key = 'book-color-theme';
  const preference = value => ['light', 'dark'].includes(value) ? value : 'system';
  let choice = 'system';
  try { choice = preference(localStorage.getItem(key)); } catch {}
  function apply() {
    const dark = choice === 'dark' || choice === 'system' && system.matches;
    root.dataset.theme = dark ? 'dark' : 'light';
    const meta = document.querySelector('meta[name="theme-color"]');
    if (meta) meta.content = dark ? '#151a21' : '#faf9f6';
    const select = document.querySelector('.theme-choice select');
    if (select) select.value = choice;
    window.dispatchEvent(new Event('bookthemechange'));
  }
  apply();
  system.addEventListener('change', apply);
  window.addEventListener('storage', e => {
    if (e.key === key || e.key === null) { choice = preference(e.newValue); apply(); }
  });
  document.addEventListener('DOMContentLoaded', () => {
    const label = document.querySelector('.theme-choice');
    if (!label) return;
    label.hidden = false;
    label.querySelector('select').value = choice;
    label.addEventListener('change', e => {
      choice = preference(e.target.value);
      try { localStorage.setItem(key, choice); } catch {}
      apply();
    });
    // The top bar has one menu per group. One menu is open at a time; Escape or a click elsewhere closes it.
    const menus = [...document.querySelectorAll('.masthead .menu')];
    for (const menu of menus) menu.addEventListener('toggle', () => {
      if (menu.open) for (const other of menus) if (other !== menu) other.open = false;
    });
    document.addEventListener('keydown', e => {
      const open = menus.find(m => m.open);
      if (e.key === 'Escape' && open) { open.open = false; open.querySelector('summary').focus(); }
    });
    document.addEventListener('click', e => { for (const m of menus) if (!m.contains(e.target)) m.open = false; });
  });
})();
