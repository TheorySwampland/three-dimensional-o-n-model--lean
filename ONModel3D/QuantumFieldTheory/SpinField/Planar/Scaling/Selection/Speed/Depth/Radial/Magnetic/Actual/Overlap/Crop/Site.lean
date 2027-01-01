module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Crop.Size
import Mathlib.Tactic.Ring

/-! Uniform estimates for one lifted test, separating the inner and outer ranges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap

open Reference
open Actual.Update.Dual (Priced)
open Reverse (Test Row normAt normAt_nonneg lift)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {s M t k a : ℕ} {q : Letters A} {V : Reverse.Row A s} {W : Reverse.Row A M} {r C : ℝ}

theorem panel (hs : M ≤ s) (hr : 0 ≤ r) (ht : 0 < t) (hv : Update.Dual.Priced q k a C V)
    (hw : Update.Dual.Priced q k a C W) (hp : 2*C*t ≤ r*M)
    (hx : ∀ n, t*n ≤ M → ∀ (hn : n ≤ M) (f : Test A n),
      |V (lift (hn.trans hs) f) - W (lift hn f)| ≤ r*normAt q k f) :
    Update.Dual.Priced q k (a+1) r (V.comp (lift hs) - W) := by
  intro n hn f
  rw [LinearMap.sub_apply,LinearMap.comp_apply,Reverse.lift_lift]
  have h₀ := normAt_nonneg q k f
  by_cases h : t*n ≤ M
  · exact (hx n h hn f).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hr (one_le_pow₀ (by simp))) h₀)
  refine (abs_sub ..).trans ((add_le_add (hv n (hn.trans hs) f) (hw n hn f)).trans ?_)
  rw [← add_mul,← add_mul,← two_mul,pow_succ',← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (far_price hr hp ht (le_of_not_ge h)) (by positivity)) h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap
end
