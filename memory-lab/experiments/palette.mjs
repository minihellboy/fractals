export function palette() {
  const style = getComputedStyle(document.documentElement);
  const color = name => style.getPropertyValue('--' + name).trim();
  return {paper: color('paper'), ink: color('ink'), blue: color('blue'), ochre: color('ochre'), line: color('line-strong')};
}

// Repaint the current model, including when the browser switches to its print palette.
export function followPalette(draw) {
  window.addEventListener('bookthemechange', draw);
  matchMedia('print').addEventListener('change', draw);
  window.addEventListener('beforeprint', draw);
  window.addEventListener('afterprint', draw);
  draw();
}
