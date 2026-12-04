const field = document.querySelector('#idea-query');
const results = document.querySelector('.idea-results');
const list = results.querySelector('ul'), status = results.querySelector('[role=status]');
const normalize = text => text.toLowerCase().normalize('NFKD').replace(/\p{M}/gu, '');
const aliases = {shadow: 'projection', shadows: 'projection', coastline: 'coast', carpets: 'carpet'};
try {
  const response = await fetch('/overview/search-index.json');
  if (!response.ok) throw new Error('Search index unavailable');
  const pages = await response.json();
  document.querySelector('.idea-search').hidden = false;
  field.addEventListener('input', () => {
    const query = normalize(field.value.trim());
    results.hidden = !query;
    list.replaceChildren();
    if (!query) return;
    const matches = pages.filter(page => {
      const terms = normalize([page.title, page.topic, page.terms].filter(Boolean).join(' '));
      return query.split(/\s+/).every(word => terms.includes(word) || aliases[word] && terms.includes(aliases[word]));
    });
    status.textContent = matches.length ? `${matches.length} matching destination${matches.length === 1 ? '' : 's'}` : 'No matches. Try a topic such as carpet, shadow, or dimension.';
    for (const page of matches) {
      const link = document.createElement('a');
      link.href = page.url; link.textContent = page.topic ? `${page.title} · ${page.topic}` : page.title;
      const item = document.createElement('li'); item.append(link); list.append(item);
    }
  });
} catch {
  // All reading routes and contents links are static and also work offline without the index.
}
