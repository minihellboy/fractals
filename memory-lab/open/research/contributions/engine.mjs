export function transitionBounds(n){
  if(!Number.isInteger(n)||n<3)throw new RangeError('N must be an integer at least 3');
  // lower bound: 3N - 8 (N even) and 3N - 9 (N odd) for N >= 6 (the 'deeper' note), exact values below that
  const m=n-1;return {lower:n>=6?3*n-(n%2?9:8):n===5?6:2,upper:m*m-3*m+(m%3===2?4:2),corners:Math.floor(m/2)};
}
export function pressure(p,t,split=0){
  const a=Math.log(2)/(1-p*p),b=2*(1-p)*a,delta=.2*split*a;
  return (b*t-Math.log(2*Math.cosh(delta*t)))/a;
}
