export function finiteBlock(n, angle = 0) {
  if (!Number.isInteger(n) || n < 2 || n > 100) throw new RangeError('Choose 2–100 points');
  if (!Number.isFinite(angle)) throw new RangeError('The angle must be finite');
  const epsilon = 2 ** -n / 100;
  const grid = Array.from({length:n}, (_,j) => j/(n-1));
  const lacunary = grid.map((_,j) => 2 ** -(j+1));
  const projected = grid.map((y,j) => epsilon * Math.cos(angle)*y + Math.sin(angle)*lacunary[j]);
  const sorted = projected.toSorted((a,b)=>a-b), diameter=sorted.at(-1)-sorted[0];
  const minGap = Math.min(...sorted.slice(1).map((x,j)=>x-sorted[j]));
  return {epsilon, grid, lacunary, projected, diameter, minGap};
}

export function angleFromSlider(n, value) {
  if (value === 0) return 0;
  const start=2**-n/(10000*n), end=Math.PI/2;
  return start*(end/start)**(value/1000);
}

export function tangentDents(k) {
  if (!Number.isInteger(k) || k<1 || k>20) throw new RangeError('Choose 1–20 columns');
  const s=Math.log((1+Math.sqrt(5))/2)/2;
  const base=t=>2*t-Math.log1p(Math.exp(-2*t));
  const slope=t=>2+2/(1+Math.exp(2*t));
  const lines=Array.from({length:k-1},(_,i)=>{
    const p=s*(i+1)/k, radius=s/(4*k), a=slope(p), h=p*a-base(p);
    const gap=t=>a*t-h-base(t);
    const eta=Math.min(Math.log(2)-h,gap(p-radius),gap(p+radius))/3;
    return {p,radius,a,h,eta,value:t=>a*t-h-eta};
  });
  return {s,base,lines,pieces:2*k-1,transitions:4*k-2};
}
