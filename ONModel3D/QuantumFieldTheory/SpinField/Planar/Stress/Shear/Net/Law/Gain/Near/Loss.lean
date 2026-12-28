module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Polynomial losses in a fixed grid observation
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Gain

open Critical MeasureTheory Filter
open scoped Topology
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Posterior StatisticalMechanics.PhaseDiagram

namespace Near



variable {D P a M : ℝ}

theorem loss (ha : 0 < a) (hD : 0 ≤ D) (hP : 0 ≤ P) (p : ℝ) :
    ∀ᶠ M : ℝ in atTop, 1 ≤ M →
      P * M^12 * Real.sqrt (D * M^p * Real.exp (-(a*M))) ≤
        P * Real.sqrt D * Real.exp (-(a/4)*M) := by
  have hb : 0 < a/4 := by positivity
  filter_upwards [(tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (24+p/2) (a/4) hb)
    |>.eventually_le_const zero_lt_one] with M he hM
  have hm : 0 < M := zero_lt_one.trans_le hM
  have hh : M ^ (24+p/2) * Real.exp (-(a/4)*M) ≤ 1 := he
  calc
    _ ≤ P * M^24 * Real.sqrt (D * M^p * Real.exp (-(a*M))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hM (show 12 ≤ (24:ℕ) by decide)) hP) (Real.sqrt_nonneg _)
    _ = P * Real.sqrt D * (M ^ (24+p/2) * Real.exp (-(a/4)*M)) *
        Real.exp (-(a/4)*M) := by
      rw [mul_assoc P (M^24), Root.Nets.sqrt_remainder hD hm, mul_assoc (P * Real.sqrt D),
        mul_assoc (M ^ (24+p/2)), ← Real.exp_add,
        show -(a/4)*M + -(a/4)*M = -(a/2*M) by ring]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) hh) (Real.exp_pos _).le

/-- The trivial variation estimate is used over the bounded
interval of smaller radii. Both branches have the same envelope. -/
theorem absorb (ha : 0 < a) (hD : 0 ≤ D) (hP : 0 ≤ P) (p L₀ : ℝ) :
    ∃ L₁ C q : ℝ, L₀ ≤ L₁ ∧ 0 ≤ C ∧ 0 < q ∧
      ∀ L M : ℝ, 1 ≤ L → L ≤ M → M ≤ 2*L →
        P * M^12 * Real.sqrt (if L₁ ≤ L then D * M^p * Real.exp (-(a*M)) else 2) ≤
          C * Real.exp (-3 * (q*M)) := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp (loss ha hD hP p)
  let L₁ := max 1 (max L₀ R)
  let Y := 2 * L₁
  let Z := P * Y^12 * Real.sqrt 2
  have hz : 0 ≤ Z := by unfold Z; positivity
  let C := max (P * Real.sqrt D) (Z * Real.exp (a/4*Y))
  have hc : 0 ≤ C := le_trans (by positivity) (le_max_left _ _)
  refine ⟨L₁,C,a/12,(le_max_left _ _).trans (le_max_right _ _),hc,by positivity,?_⟩
  intro L M hL hle hM
  have hm : 0 < M := zero_lt_one.trans_le (hL.trans hle)
  rw [show -3 * (a/12*M) = -(a/4)*M by ring]
  split
  next h =>
    have hRM : R ≤ M :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (h.trans hle))
    exact (hR M hRM (hL.trans hle)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  next h =>
    have hMY : M ≤ Y := hM.trans (mul_le_mul_of_nonneg_left (le_of_not_ge h) zero_le_two)
    calc
      _ ≤ Z := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hm.le hMY 12) hP) (Real.sqrt_nonneg _)
      _ ≤ Z * Real.exp (a/4*Y + -(a/4)*M) :=
        le_mul_of_one_le_right hz (Real.one_le_exp_iff.mpr (by nlinarith only [hMY,ha]))
      _ ≤ _ := by
        rw [Real.exp_add, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

end Near

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Gain
end
