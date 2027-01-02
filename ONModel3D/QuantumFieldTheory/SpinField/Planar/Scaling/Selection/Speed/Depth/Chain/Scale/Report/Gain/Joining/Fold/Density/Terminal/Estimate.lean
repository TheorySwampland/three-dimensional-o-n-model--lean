module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Terminal.Read
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The convolution of two terminal readings loses at most one factor for the number of retained coefficients and two factors of the row price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Terminal

open Finset WordJet PowerSeries
open Real (exp)
variable {k : ℕ} {s h g v : Direction} {B D E : ℝ}

def factor (k : ℕ) := 1 + ((k:ℝ)+1)^2 + ((k:ℝ)+1)

theorem factor_one (k : ℕ) : 1 ≤ factor k :=
  (le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (by positivity))

theorem product (hg : ∀ j ≤ k, |coeff j g| ≤ B*D)
    (hv : ∀ j ≤ k, |coeff j v| ≤ B*E) :
    |coeff k (g*v)| ≤ ((k:ℝ)+1) * (B*D*(B*E)) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (B*D*(B*E)) ?_).trans_eq ?_
  · intro i hi
    rw [abs_mul]
    have hh := hg _ (mem_range_succ_iff.mp hi)
    exact mul_le_mul hh (hv _ (Nat.sub_le k i)) (abs_nonneg _) ((abs_nonneg _).trans hh)
  rw [card_range,nsmul_eq_mul,Nat.cast_succ]

theorem estimate (hB : 1 ≤ B) (hD : 0 < D) (hE : 1 ≤ E)
    (hs : |coeff k s| ≤ B*D)
    (hh : |coeff k h| ≤ B*((((k:ℝ)+1)*E)*(((k:ℝ)+1)*D)))
    (hg : ∀ j ≤ k, |coeff j g| ≤ B*D)
    (hv : ∀ j ≤ k, |coeff j v| ≤ B*E) :
    |coeff k (s - (h - g*v))| ≤ factor k * B^2 * D * E := by
  have h₁ := zero_le_one.trans hB
  have h₂ := zero_le_one.trans hE
  have h₃ : B ≤ B^2 := by rw [sq]; exact le_mul_of_one_le_left h₁ hB
  rw [map_sub,map_sub]
  refine (abs_sub _ _).trans ((add_le_add hs ((abs_sub _ _).trans
    (add_le_add hh (product hg hv)))).trans ?_)
  refine (add_le_add (show B*D ≤ B^2*D*E from
    (mul_le_mul_of_nonneg_right h₃ hD.le).trans
      (le_mul_of_one_le_right (by positivity) hE))
    (add_le_add (mul_le_mul_of_nonneg_right h₃ (by positivity))
      le_rfl)).trans_eq ?_
  unfold factor
  ring

theorem factor_eq (a H t k : ℕ) (C γ D E : ℝ) :
    factor k * (((k:ℝ)+1)*(C*exp (γ/2*t)*(1+H)^a))^2 * D * E =
      (factor k * (((k:ℝ)+1)*C)^2) * (1+H)^(a*2)*exp (γ*t)*D*E := by
  rw [pow_mul,show exp (γ*t) = exp (γ/2*t)^2 by rw [sq,← Real.exp_add]; congr 1; ring]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Terminal
end
