module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cut.Input
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag.Continuous
public import ONModel3D.StatisticalMechanics.ExternalField.Mixed.Action
import Mathlib.Tactic

/-! Integrating a fixed exterior mark record gives a positive linear
functional. The sum over all records restores the original spin integral. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cut

open MeasureTheory ExternalField
open ShortArm.Flag (Bond axis)
open LeeYang (prior)

variable {N : ℕ+} {a : Fin N} {Λ : Finset Site} {w : Profile N} {β : ℝ}
  {B D : Finset Bond} {F G : Pattern N Λ → ℝ}

theorem integrable_mass (β : ℝ) (a : Fin N) (w : Profile N) (B D : Finset Bond)
    (hF : Continuous F) :
    Integrable (fun σ => F σ * Flag.weight β B (axis a σ) D * Real.exp (action β Λ w 0 σ))
      (prior ↥Λ N) :=
  ((hF.mul (Flag.continuous_weight_on β a Λ B D)).mul
    (Mixed.continuous_action β Λ w 0).rexp).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem mass_nonneg (hβ : 0 ≤ β) (hF : ∀ σ, 0 ≤ F σ) :
    0 ≤ mass β a Λ w B D F :=
  integral_nonneg fun σ => mul_nonneg
    (mul_nonneg (hF σ) (Flag.weight_nonneg hβ _ _ _)) (Real.exp_pos _).le

theorem mass_mono (hβ : 0 ≤ β) (hF : Continuous F) (hG : Continuous G)
    (hle : ∀ σ, F σ ≤ G σ) : mass β a Λ w B D F ≤ mass β a Λ w B D G :=
  integral_mono (integrable_mass β a w B D hF) (integrable_mass β a w B D hG)
    fun σ => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hle σ) (Flag.weight_nonneg hβ _ _ _)) (Real.exp_pos _).le

theorem mass_add (hF : Continuous F) (hG : Continuous G) :
    mass β a Λ w B D (fun σ => F σ + G σ) =
      mass β a Λ w B D F + mass β a Λ w B D G := by
  simp only [mass, add_mul]
  exact integral_add (integrable_mass β a w B D hF) (integrable_mass β a w B D hG)

theorem mass_sub (hF : Continuous F) (hG : Continuous G) :
    mass β a Λ w B D (fun σ => F σ - G σ) =
      mass β a Λ w B D F - mass β a Λ w B D G := by
  simp only [mass, sub_mul]
  exact integral_sub (integrable_mass β a w B D hF) (integrable_mass β a w B D hG)

theorem mass_const_mul (c : ℝ) (F : Pattern N Λ → ℝ) :
    mass β a Λ w B D (fun σ => c * F σ) = c * mass β a Λ w B D F := by
  simp only [mass,mul_assoc,integral_const_mul]

theorem mass_const (c : ℝ) : mass β a Λ w B D (fun _ => c) =
    c * mass β a Λ w B D (fun _ => 1) := by
  simpa only [mul_one] using mass_const_mul (β := β) (a := a) (Λ := Λ)
    (w := w) (B := B) (D := D) c (fun _ => 1)

theorem total_mass (β : ℝ) (a : Fin N) (w : Profile N) (B : Finset Bond)
    (hF : Continuous F) :
    ∑ D ∈ B.powerset, mass β a Λ w B D F =
      ∫ σ, F σ * Real.exp (action β Λ w 0 σ) ∂prior ↥Λ N := by
  unfold mass
  rw [← integral_finsetSum _ (fun D _ => integrable_mass β a w B D hF)]
  simp only [← Finset.sum_mul,← Finset.mul_sum,Flag.weight_sum,mul_one]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cut
