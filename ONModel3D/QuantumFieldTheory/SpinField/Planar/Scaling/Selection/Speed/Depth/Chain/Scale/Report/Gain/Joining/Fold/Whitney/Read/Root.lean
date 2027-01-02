module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Read.Radius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Read the positive branch of the inverse root without a uniform lower bound on individual atoms. Only the size of the two-site normalizer enters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Read

open Critical Filter Finset Real WordJet PowerSeries TreeJet
open scoped Classical Topology

variable {A I : Type} {k j : ℕ} {r R t E B H M δ η : ℝ} {u v : Direction}

theorem residual (hR : 1 ≤ R) (k : ℕ) (f : Direction) :
    R * |WordJet.read k f - coeff 0 f| ≤ testNorm k R f := by
  rw [WordJet.read,testNorm,radius_eq,sum_range_succ',sum_range_succ',add_sub_cancel_right]
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg (apply_nonneg ..) (by positivity))
  have hr := zero_le_one.trans hR
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hr).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [realNorm_eq,abs_of_nonneg hr,mul_comm]
  exact mul_le_mul_of_nonneg_left (le_self_pow₀ hR (Nat.succ_ne_zero _)) (abs_nonneg _)

theorem positive (hR : 2 ≤ R) (h : testNorm k (t*R) u ≤ 2*coeff 0 u) :
    0 ≤ value k t u := by
  have h₁ := (residual (by linarith only [hR] : 1 ≤ R) k (PowerSeries.rescale t u)).trans
    ((norm k R t u).trans_le h)
  rw [coeff_rescale,pow_zero,one_mul] at h₁
  have h₂ := (mul_le_mul_of_nonneg_right hR (abs_nonneg _)).trans h₁
  change 0 ≤ WordJet.read k (PowerSeries.rescale t u)
  linarith only [h₂,neg_le_abs (WordJet.read k (PowerSeries.rescale t u) - coeff 0 u)]

theorem square (hR : 1 ≤ R) (hd : (R⁻¹)^(k+1) ≤ E)
    (h : v * (u*u) = 1) (hu : testNorm k (t*R) u ≤ M) (hv : testNorm k (t*R) v ≤ M) :
    |value k t v * (value k t u)^2 - 1| ≤ 2*E*M^3 := by
  have he := (pow_nonneg (inv_nonneg.mpr (zero_le_one.trans hR)) (k+1)).trans hd
  have hm := (apply_nonneg ..).trans hu
  have hx := (map_mul_le_mul (testNorm k (t*R)) u u).trans
    (mul_le_mul hu hu (apply_nonneg ..) hm)
  have h₁ := (product hR k t v (u*u)).trans (mul_le_mul hd
    (mul_le_mul hv hx (apply_nonneg ..) hm) (mul_nonneg (apply_nonneg ..) (apply_nonneg ..)) he)
  have h₂ := (product hR k t u u).trans (mul_le_mul hd
    (mul_le_mul hu hu (apply_nonneg ..) hm) (mul_nonneg (apply_nonneg ..) (apply_nonneg ..)) he)
  rw [h,one] at h₁
  have h₃ := mul_le_mul ((bound hR k t v).trans hv) h₂ (abs_nonneg _) hm
  rw [← abs_mul] at h₃
  have hh := (abs_add_le _ _).trans (add_le_add h₃ h₁)
  rw [show value k t v * (value k t u)^2 - 1 =
    value k t v * (value k t u * value k t u - value k t (u*u)) +
      (value k t v * value k t (u*u)-1) by ring]
  exact hh.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Read
end
