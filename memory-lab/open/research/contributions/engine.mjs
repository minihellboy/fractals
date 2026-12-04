import {bounds} from '../deeper/engine.mjs';

export function transitionBounds(n) {
  return {...bounds(n), corners: Math.floor((n - 1) / 2)};
}
export function pressure(p,t,split=0){
  const a=Math.log(2)/(1-p*p),b=2*(1-p)*a,delta=.2*split*a;
  return (b*t-Math.log(2*Math.cosh(delta*t)))/a;
}
