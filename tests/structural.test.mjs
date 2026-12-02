import test from 'node:test';
import assert from 'node:assert/strict';
import {finiteBlock,angleFromSlider,tangentDents} from '../memory-lab/open/research/structural/engine.mjs';
import {transitionBounds} from '../memory-lab/open/research/contributions/engine.mjs';

test('thin-block separation survives both signs of the allowed angular perturbation',()=>{
  for(const n of [2,3,8,16,24]){
    const epsilon=2**-n/100;
    for(const sign of [-1,0,1]){
      const b=finiteBlock(n,sign*epsilon/(101*n));
      assert.ok(b.minGap>epsilon/(2*n));
      assert.ok(b.diameter<2*epsilon);
    }
    const b=finiteBlock(n,Math.PI/2);
    assert.ok(Math.abs(b.diameter-(.5-2**-n))<1e-14);
    assert.equal(angleFromSlider(n,0),0);
    assert.ok(Math.abs(angleFromSlider(n,1000)-Math.PI/2)<1e-14);
  }
});

test('separated tangent dents have the required unique winners and return to the base',()=>{
  for(let k=1;k<=9;k++){
    const {s,base,lines}=tangentDents(k);
    const winner=t=>{const vs=[base(t),...lines.map(l=>l.value(t))];return vs.indexOf(Math.min(...vs));};
    assert.equal(winner(0),0);assert.equal(winner(s),0);
    for(let i=0;i<lines.length;i++){
      const line=lines[i];
      assert.equal(winner(line.p),i+1);
      assert.equal(winner(line.p-line.radius),0);
      assert.equal(winner(line.p+line.radius),0);
      assert.ok(line.a>1 && line.h+line.eta<Math.log(2));
    }
  }
});

test('updated transition bounds retain exact small cases and a nonempty interval',()=>{
  for(const [n,lo,hi] of [[3,2,2],[4,2,2],[5,6,6],[6,10,14],[7,12,20],[8,16,30],[40,112,1406]]){
    const b=transitionBounds(n);assert.equal(b.lower,lo);assert.equal(b.upper,hi);
  }
  for(let n=3;n<=1000;n++){const b=transitionBounds(n);assert.ok(b.lower<=b.upper);assert.ok(b.corners<=b.lower);}
});
