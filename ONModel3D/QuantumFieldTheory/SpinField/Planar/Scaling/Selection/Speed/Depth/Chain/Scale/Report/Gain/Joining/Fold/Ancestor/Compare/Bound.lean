module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Compare.Threshold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Read
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Use fourth moments of a full jet for the tests produced by every positive order of an exterior projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

open UniqueCFT.Report (Law)
variable {Ω : Type} [Fintype Ω] {p : Law Ω} {f g : Ω → ℝ} {A B R δ : ℝ}

variable {U V : Ω → Direction} {k j : ℕ}

theorem fourth_coefficient (h : BoundedJet p k 4 A U) (hj : j ≤ k) :
    p.mean (fun y => coeff j (U y) ^ 4) ≤ A ^ 4 := by
  unfold BoundedJet at h
  refine (p.mean_mono ?_).trans h.bound
  intro y
  have he : |coeff j (U y)| ≤ testNorm k 1 (U y) := by
    simpa only [testNorm,realNorm_eq,abs_one,one_pow,mul_one] using
      coeff_le_radius realNorm k 1 hj (U y)
  exact le_trans (by rw [show 4 = 2*2 from rfl,pow_mul,pow_mul,sq_abs] : coeff j (U y)^4 ≤ |coeff j (U y)|^4)
    (pow_le_pow_left₀ (abs_nonneg _) (he.trans (le_abs_self _)) 4)

theorem contrast_square (hu : p.mean (fun y => |coeff j (U y)|^2) ≤ A)
    (hv : p.mean (fun y => |coeff j (V y)|^2) ≤ B) :
    p.mean (fun y => coeff j (U y - V y) ^ 2) ≤ 2*(A+B) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add hu hv) (by norm_num : (0:ℝ) ≤ 2))
  rw [← Law.mean_add,← Law.mean_const_mul]
  apply p.mean_mono
  intro y
  rw [map_sub,sq_abs,sq_abs]
  nlinarith [sq_nonneg (coeff j (U y)+coeff j (V y))]

theorem signed_moment (hR : 0 < R) (hv : BoundedJet p k 4 B V)
    (hd : p.mean (fun y => coeff j (U y) ^ 2) ≤ A)
    (hl : ∀ u : Ω → ℝ, (∀ y, |u y| ≤ 1) →
        |p.mean (fun y => u y * coeff j (U y))| ≤ δ) :
    |p.mean (fun y => coeff (k-j) (V y) * coeff j (U y))| ≤
        R*δ + R⁻¹*(A+B^4) :=
  test_tail hR hl hd (fourth_coefficient hv (Nat.sub_le _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
