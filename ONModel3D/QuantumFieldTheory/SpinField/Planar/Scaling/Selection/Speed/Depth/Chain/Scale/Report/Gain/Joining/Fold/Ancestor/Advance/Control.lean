module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Control
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Apply one uniform high moment to the sequence of successively lower degrees in the exterior recurrence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

namespace Advance

open UniqueCFT.Report (Law)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)

variable {Ω X : Type} [Fintype Ω] {p : Law Ω} {f : Ω → Direction} {k d r s : ℕ} {B : ℝ}

theorem weaken (h : BoundedJet p k s B f) (hB : 0 < B)
    (hd : d ≤ k) (hr : 0 < r) (hs : r ≤ s) :
    BoundedJet p d r (2*B) f := by
  have he := Moment.lower h hB hr hs
  refine he.dom fun x => ?_
  rw [abs_of_nonneg (apply_nonneg ..),abs_of_nonneg (apply_nonneg ..)]
  simp only [testNorm,radius_eq,realNorm_eq,abs_one,one_pow,mul_one]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hd))
    (fun _ _ _ => abs_nonneg _)

theorem order_le (k r d : ℕ) : order k r d ≤ order k r 0 := by
  unfold order
  rw [Nat.sub_zero]
  exact Nat.mul_le_mul_right r (Nat.pow_le_pow_right (by decide : 0 < 4) (Nat.sub_le _ _))

theorem controlled {c : Ω → X} (hr : 0 < r) (hB : 0 < B)
    (h : ∀ x, constantCoeff (f x) = 1)
    (hw : BoundedJet p k (order k r 0) B f)
    (hi : BoundedJet p k (2*order k r 0) B (fun x => (project univ p.mass c f x)⁻¹)) :
    Controlled p c f k r (2*B+1) := by
  refine ⟨h,fun d hd => ?_,fun d hd => ?_⟩
  · have hs := weaken hw hB hd (order_pos k d hr) (order_le k r d)
    have hu := unit_bound p (d+1) (order k r d) (u := fun _ => 1)
      (fun _ => (abs_one : |(1:ℝ)| = 1).le)
    simpa only [map_one] using hs.minus hu (order_pos k d hr)
  have hu := order_pos k (d+1) hr
  exact (weaken hi hB hd (by positivity : 0 < 2*order k r (d+1))
    (Nat.mul_le_mul_left _ (order_le _ _ _))).mono (le_add_of_nonneg_right zero_le_one)

end Advance


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
