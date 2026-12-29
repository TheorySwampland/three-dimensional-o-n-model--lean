module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Tilt.Around.Repeat.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Tilt.Around.Repeat.Power
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Ring

/-! # Alternating a path observable and its adjoint around an angled cycle -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Tilt

open Matrix

/-- The trace of the repeated Gram operator is the cycle sum with the
rotated forward and reflected path observables. -/
theorem repeat_trace (n : ℕ) (L b : ℕ+) (h p : ℕ) (_hp : 0 < p) (_hh : 0 < h)
    (hm : p*h = L.val) (f : (Fin (h+1) → Layer n L b) → ℂ) :
    let A := Chess.openPath (halfMap n L b) h f
    ((A*Aᴴ)^p).trace = ∑ x : ZMod (2*L.val) → Layer n L b,
      (∏ j, halfMap n L b (x j) (x (j+1))) * repeatMark n L b h p f x := by
  dsimp only
  rw [repeat_openPath n L b h f p hm]
  have hlen : (h+h)*p = 2*L.val := by rw [← hm]; ring
  let F := repeatedBlock n L b h (blockMark n L b h f) p
  let G (z : Fin (2*L.val+1) → Layer n L b) :=
    F (fun d => z (d.cast (congrArg (·+1) hlen)))
  have hcast := Chess.openPath_cast (halfMap n L b) hlen G
  have hf : (fun z => G (fun d => z (d.cast (congrArg (·+1) hlen.symm)))) = F := by
    rfl
  rw [hf] at hcast
  change (Chess.openPath (halfMap n L b) ((h+h)*p) F).trace = _
  rw [hcast, Chess.trace_openPath]
  refine Finset.sum_congr rfl fun x _ => congrArg (_ * ·) ?_
  simp only [G, F, repeatedBlock, repeatMark]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hn (u : Fin (h+1)) : (h+h)*i.val+u.val = 2*i.val*h+u.val := by ring
  have hr (u : Fin (h+1)) : (h+h)*i.val+(h+u.rev.val) = 2*(i.val+1)*h-u.val := by
    rw [Fin.val_rev, show 2*(i.val+1)*h = (h+h)*i.val+(h+h) by ring]
    omega
  have ha (u : Fin (h+1)) : ((h : ℤ)-(u.val : ℤ)) + (i.val : ℤ)*(h : ℤ) =
      ((i.val : ℤ)+1)*(h : ℤ)-(u.val : ℤ) := by ring
  simp only [blockMark, flip, Fin.val_cast, rot_add, hn, hr, ha]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Tilt
end
