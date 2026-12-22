module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Orientation.Visit
import Mathlib.Tactic.Abel

/-! The directed background kernel of `switch/background.md`, (1).
The common direction is fixed while one orientation is reversed up to
the marked site. Only the background coefficient needs to be positive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch

open StatisticalMechanics.PhaseDiagram XY

variable {I E : Type} [Fintype I] [Fintype E] (g : Graph I E) {J : E → ℝ}

def background (J : E → ℝ) (P : Charge I) (i j : I) : ℝ :=
  fourier g.charge J (P * evaluation i / evaluation j) / fourier g.charge J P

theorem background_nonneg (hJ : ∀ e, 0 ≤ J e) (P : Charge I) (i j : I) :
    0 ≤ background g J P i j :=
  div_nonneg (fourier_nonneg _ hJ _) (fourier_nonneg _ hJ _)

theorem background_self (P : Charge I) (hp : 0 < fourier g.charge J P) (i : I) :
    background g J P i i = 1 := by
  rw [background,mul_div_cancel_right,div_self hp.ne']

theorem background_one (J : E → ℝ) (i j : I) :
    background g J 1 i j = fourier g.charge J (evaluation i / evaluation j) := by
  rw [background,one_mul,fourier_one,div_one]

local macro "balance_charge" : tactic =>
  `(tactic| (apply Additive.ofMul.injective
             simp only [ofMul_mul,ofMul_div,ofMul_pow,ofMul_inv]
             abel))

theorem Mass.background_total (hJ : ∀ e, 0 ≤ J e) (P : Charge I)
    (hp : 0 < fourier g.charge J P) (i j : I) :
    Mass g J (fun l => orient l (evaluation i / evaluation j) *
      orient l ((P * evaluation i / evaluation j) / P⁻¹))
      (background g J P i j * fourier g.charge J P ^ 2) := by
  have h := Mass.fourier_product g hJ (P * evaluation i / evaluation j) P⁻¹
  have he : P * evaluation i / evaluation j * P⁻¹ = evaluation i / evaluation j := by
    balance_charge
  rw [he,Current.fourier_inv] at h
  rw [background,sq,← mul_assoc,div_mul_cancel₀ _ hp.ne']
  exact h

theorem Mass.background_hit (hJ : ∀ e, 0 ≤ J e) (P : Charge I)
    (hp : 0 < fourier g.charge J P) (i j x : I) :
    Mass g J (fun l => orient l (evaluation i * evaluation j / evaluation x ^ 2) *
      orient l ((P * evaluation i / evaluation j) / P⁻¹))
      (background g J P i x * background g J P x j * fourier g.charge J P ^ 2) := by
  let A := P * evaluation i / evaluation x
  let B := P * evaluation x / evaluation j
  have h := Mass.fourier_product g hJ A B⁻¹
  have hα : A * B⁻¹ = evaluation i * evaluation j / evaluation x ^ 2 := by
    unfold A B
    balance_charge
  have hδ : A / B⁻¹ = P * evaluation i / evaluation j / P⁻¹ := by
    unfold A B
    balance_charge
  rw [hα,hδ,Current.fourier_inv] at h
  rw [background,background,div_mul_div_comm,← sq,div_mul_cancel₀ _ (pow_pos hp 2).ne']
  exact h

theorem background_mul_le (hJ : ∀ e, 0 ≤ J e) (P : Charge I)
    (hp : 0 < fourier g.charge J P) (i j x : I) :
    background g J P i x * background g J P x j ≤ background g J P i j := by
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  exact (Mass.background_hit g hJ P hp i j x).mono (Mass.background_total g hJ P hp i j)
    hJ fun l => mul_le_mul_of_nonneg_right (orient_visit_le l i j x) (orient_nonneg l _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch
end
