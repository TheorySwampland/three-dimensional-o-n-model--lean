module

public import ONModel3D.StatisticalMechanics.Cylinder.Depletion.Disk.Average

/-! Averaging the field term cancels the denominator of the path reading.
For the transverse test the open source at the initial site is bounded by
the full longitudinal partition function. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion.Disk

open MeasureTheory LeeYang
open FixedCenter.Large
open FixedCenter.Large.Sign (Blind integrable_of_continuous)
open Cylinder.Sign (axis interaction mass first action)

variable {I : Type} {N : ℕ+} {b : Fin N}

private theorem blind_observation (a b : Fin N) (F : (I → ℝ) → ℝ) :
    Blind a (fun σ : I → Spin N => F |coord b σ|) :=
  fun ε σ => congrArg F (abs_coord_flip a b ε σ)

variable [AddCommGroup I] [Fintype I] [DecidableEq I] {F : (I → ℝ) → ℝ}

theorem integral_charge (hb : b ≠ 0) (β : ℝ) (p : Site →+ I) (h : ℝ) (j : I)
    (hF : Continuous F) :
    (∫ σ, charge β p h j F |axis σ| ∂Ghost.law N β p h) =
      (∫ σ, weight (interaction β p) b σ *
        (Wick.partition (interaction β p) |coord b σ| *
          Wick.path (interaction β p) (fun _ y => h * mass (interaction β p) (fun _ => h) y * F y)
            j |axis σ|) ∂prior I N) / LeeYang.partition (action (N := N) β p h) := by
  have ht : Continuous fun σ : I → Spin N => charge β p h j F |axis σ| :=
    (continuous_charge hF).comp continuous_abs_axis
  rw [integral_pair hb β p h ht (blind_observation 0 0 _) (blind_observation b 0 _)]
  refine congrArg (· / _) (integral_congr_ae (ae_of_all _ fun σ => ?_))
  dsimp only [charge]
  rw [mul_assoc (Wick.partition _ _), div_mul_cancel₀ _ (Sign.mass_pos _).ne']

theorem source_le (hb : b ≠ 0) (β : ℝ) (p : Site →+ I) (h : ℝ) (j : I)
    (hF : Continuous F) (hF₀ : ∀ x, 0 ≤ F x) :
    (∫ σ, weight (interaction β p) b σ *
      (Wick.partition (interaction β p) |coord b σ| * F |coord b σ| *
        first (interaction β p) (fun _ => h) j |axis σ|) ∂prior I N) /
      LeeYang.partition (action (N := N) β p h) ≤
        ∫ σ, F (fun i => |(σ i).val b|) ∂Ghost.law N β p h := by
  have hc : Continuous fun σ : I → Spin N => |coord b σ| := Depletion.continuous_coord b
  have ht : Continuous fun σ : I → Spin N => F |coord b σ| := hF.comp hc
  change _ ≤ ∫ σ, F |coord b σ| ∂Ghost.law N β p h
  rw [integral_pair hb β p h ht (blind_observation 0 b _) (blind_observation b b _)]
  refine div_le_div_of_nonneg_right ?_ (LeeYang.partition_pos Sign.continuous_action).le
  have hw := continuous_weight (interaction β p) b
  have hz : Continuous fun σ : I → Spin N => Wick.partition (interaction β p) |coord b σ| *
      F |coord b σ| := (Wick.continuous_partition.comp hc).mul ht
  refine integral_mono (integrable_of_continuous
    (hw.mul (hz.mul ((Sign.continuous_first j).comp continuous_abs_axis))))
    (integrable_of_continuous
      (hw.mul (hz.mul (Sign.continuous_mass.comp continuous_abs_axis)))) fun σ => ?_
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (Wick.partition_pos _).le (hF₀ _))) (Real.exp_pos _).le
  have h₁ := Sign.abs_m_le (c := fun _ => h) (Sign.interaction_symm β p) |axis σ| j
  have h₂ : |(|axis σ|) j| ≤ 1 := by
    rw [abs_of_nonneg ((axis_mem σ).1 j)]
    exact (axis_mem σ).2 j
  exact (div_le_one (Sign.mass_pos _)).mp ((le_abs_self _).trans (h₁.trans h₂))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion.Disk
