import test from 'node:test';
import assert from 'node:assert/strict';
import {dimensionEvidence, GAP_PARAMETER, occupationFamily} from '../memory-lab/open/research/engine.mjs';

test('the algebraic gap is attached to the exact parameter, not a decimal neighborhood',()=>{
  const exact=dimensionEvidence(GAP_PARAMETER,true), rounded=dimensionEvidence(.54314,true);
  assert.ok(exact.lower>exact.box);
  assert.equal(rounded.lower,rounded.box);
  assert.equal(dimensionEvidence(.7).upper,1 + Math.log2(1.4882));
  assert.equal(dimensionEvidence(.700001).upper,2);
  for(const a of [.35,.49,.5])assert.equal(dimensionEvidence(a).upper,1);
  assert.ok(dimensionEvidence(.501).lower>1);
});

test('occupation rows conserve probability and respect reflection symmetry',()=>{
  for(const a of [.55,.7,.95]){
    const grid=occupationFamily(a,64,11,11);
    for(let i=0;i<grid.rows;i++){
      const p=grid.profiles[i], opposite=grid.profiles[grid.rows-1-i];
      const integral=p.density.reduce((s,v)=>s+v*grid.dy,0);
      assert.ok(Math.abs(integral-1)<1e-12,'each row represents the same unit mass');
      assert.ok(Math.abs(p.l2-opposite.l2)<1e-10,'x -> 1-x exchanges opposite tilts after centering');
      assert.ok(p.l2<=grid.maxL2);
    }
  }
});

test('refining nested height bins cannot decrease estimated L2 or peak density',()=>{
  const coarse=occupationFamily(.7,32,7,12),fine=occupationFamily(.7,128,7,12);
  for(let row=0;row<7;row++){
    assert.ok(fine.profiles[row].l2>=coarse.profiles[row].l2-1e-12);
    assert.ok(fine.profiles[row].peak>=coarse.profiles[row].peak-1e-12);
  }
});
