module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Array.Functional.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Array.Functional.Fold
import Mathlib.Tactic.Ring

/-! # Decay for eight independent time filters -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab

namespace Cancellation

/-- One analytic time cancellation and two tilted extrapolations suffice
to control an eightfold array of independent linear time filters. -/
theorem array_decay {m : ℕ} (P : Fin 8 → (ℤ → ℂ) →ₗ[ℂ] ℂ) {H : Fin 8 → ℕ}
    (hc : ∀ i, Cancellation m (H i) (P i)) (hm : 0 < m)
    (F : (Fin 7 → ℤ) → ℤ → ℤ → ℤ → ℂ)
    (hx : ∀ a, Inside m a → ∀ j : ℤ, j.natAbs ≤ 100*m →
      Samples (2*m) (Real.exp m) fraction (fun k => F a k 0 j))
    (hy : ∀ a, Inside m a → ∀ k : ℕ, m ≤ k → k ≤ 2*m →
      ∀ j : ℤ, j.natAbs ≤ 100*m → Samples (2*m) (Real.exp m) fraction (fun l => F a k l j))
    (ht : ∀ a, Inside m a → ∀ k : ℕ, m ≤ k → k ≤ 2*m →
      ∀ l : ℕ, m ≤ l → l ≤ 2*m →
        Samples (100*m) (Real.exp m) (Real.exp (-(4000*(H 0 : ℝ)))) (F a k l)) :
    ‖functionalSampleMap (fun i : Fin 7 => P i.succ) (fun a => P 0 (F a 0 0))‖ ≤
      Real.exp (-1410*m) := by
  refine (sample_bound (fun i : Fin 7 => P i.succ) (fun i => H i.succ)
    (fun i => hc i.succ) _ (Real.exp_pos _).le fun a ha =>
      (hc 0).double_cross hm (F a) (hx a ha) (hy a ha) (ht a ha)).trans ?_
  rw [← Real.exp_natCast_mul, ← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by norm_num; ring))

end Cancellation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab
end
