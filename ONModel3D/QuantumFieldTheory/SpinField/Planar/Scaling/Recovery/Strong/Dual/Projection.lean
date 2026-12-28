module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Cell
import Mathlib.Tactic.Ring

/-! # Pairing a conditional expectation with a cell residual

The record uses only the observed spins. On every atom, including
the null atoms, the signed difference of the two test means is the
mean of the original observable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Dual

open Critical Scaling MeasureTheory Filter
open Cell (read mean information)
local notation "Ω" => SpinConfiguration 2

variable (ν : ProbabilityMeasure Ω) (b : ℕ → Cut) (j : ℕ)
    {T : Set Site} {F : Ω → Field 2} {X Y Z : Ω → ℝ} {ε : ℝ}

private theorem integrable_test (hX : Measurable X) (hx : ∀ σ, X σ ∈ Set.Icc (0:ℝ) 1) :
    Integrable X ν.toMeasure :=
  Integrable.of_bound hX.aestronglyMeasurable 1 (Eventually.of_forall fun σ => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hx σ).1]
    exact (hx σ).2)

private theorem mean_sub (hF : Measurable F)
    (hd : DependsOn (fun σ => read b j (F σ)) T) (hY : Integrable Y ν.toMeasure)
    (hX : Integrable X ν.toMeasure) (hZ : Integrable Z ν.toMeasure)
    (he : ν.toMeasure[Y | information T] =ᵐ[ν.toMeasure] X - Z) (r : Cell.Row j) :
    mean ν b j F Y r = mean ν b j F X r - mean ν b j F Z r := by
  have hm : MeasurableSet[information T] (Cell.atom b j F r) :=
    (Cell.measurable_local ((Cell.measurable_read b j).comp hF) hd)
      (measurableSet_singleton r)
  rw [Cell.mean,Cell.mean,Cell.mean,← sub_div,
    ← setIntegral_condExp (Cell.information_le T) hY hm,
    integral_congr_ae (ae_restrict_of_ae he)]
  simp_rw [Pi.sub_apply,integral_sub hX.integrableOn hZ.integrableOn]

private theorem project (hF : Measurable F) (hd : DependsOn (fun σ => read b j (F σ)) T)
    (hY : Integrable Y ν.toMeasure) (hX : Measurable X) (hT : DependsOn X T)
    (hx : ∀ σ, X σ ∈ Set.Icc (0:ℝ) 1) :
    let d := fun σ => (ν.toMeasure[Y | information T]) σ - mean ν b j F Y (read b j (F σ))
    Integrable (fun σ => d σ * residual ν b j F X σ) ν.toMeasure ∧
    (∫ σ, d σ * residual ν b j F X σ ∂ν.toMeasure) =
      ∫ σ, Y σ * residual ν b j F X σ ∂ν.toMeasure := by
  intro d
  let y := residual ν b j F X
  let u := fun σ => mean ν b j F Y (read b j (F σ))
  let v := ν.toMeasure[Y | information T]
  have hu : Integrable u ν.toMeasure := Cell.integrable_row ν b j hF _
  have hv : Integrable v ν.toMeasure := integrable_condExp
  have h₁ : Measurable y := Cell.measurable_residual ν b j hF hX
  have h₂ : ∀ᵐ σ ∂ν.toMeasure, ‖y σ‖ ≤ 1 := Eventually.of_forall fun σ =>
    (Real.norm_eq_abs _).trans_le (Cell.abs_residual ν b j F hx σ)
  have h₃ : DependsOn y T := by
    intro σ τ he
    rw [show y = residual ν b j F X from rfl,Cell.residual_eq,Cell.residual_eq,hT he,
      show read b j (F σ) = read b j (F τ) from hd he]
  have hm : Measurable[information T] y := Cell.measurable_local h₁ h₃
  have hup : (∫ σ, u σ * y σ ∂ν.toMeasure) = 0 := by
    simpa only [u,y,mul_comm] using Cell.integral_mul ν b j hF hX hx (mean ν b j F Y)
  have he := condExp_mul_of_stronglyMeasurable_right hm.stronglyMeasurable
    (hY.mul_bdd h₁.aestronglyMeasurable h₂) hY
  refine ⟨(hv.sub hu).mul_bdd h₁.aestronglyMeasurable h₂,?_⟩
  change (∫ σ, (v σ - u σ) * y σ ∂ν.toMeasure) = ∫ σ, Y σ * y σ ∂ν.toMeasure
  simp_rw [sub_mul]
  rw [integral_sub (hv.mul_bdd h₁.aestronglyMeasurable h₂)
    (hu.mul_bdd h₁.aestronglyMeasurable h₂),hup,sub_zero]
  exact (integral_congr_ae he).symm.trans
    (integral_condExp (μ := ν.toMeasure) (f := Y * y) (Cell.information_le T))

theorem energy (hF : Measurable F) (hd : DependsOn (fun σ => read b j (F σ)) T)
    (hY : Integrable Y ν.toMeasure) (hX : Measurable X) (hT : DependsOn X T)
    (hx : ∀ σ, X σ ∈ Set.Icc (0:ℝ) 1) (hZ : Measurable Z) (hU : DependsOn Z T)
    (hz : ∀ σ, Z σ ∈ Set.Icc (0:ℝ) 1)
    (he : ν.toMeasure[Y | information T] =ᵐ[ν.toMeasure] X - Z) :
    (∫ σ, ((ν.toMeasure[Y | information T]) σ - mean ν b j F Y (read b j (F σ)))^2
      ∂ν.toMeasure) = (∫ σ, Y σ * residual ν b j F X σ ∂ν.toMeasure) -
      ∫ σ, Y σ * residual ν b j F Z σ ∂ν.toMeasure := by
  obtain ⟨hu,hu'⟩ := project ν b j hF hd hY hX hT hx
  obtain ⟨hv,hv'⟩ := project ν b j hF hd hY hZ hU hz
  have hm := mean_sub ν b j hF hd hY (integrable_test ν hX hx) (integrable_test ν hZ hz) he
  rw [← hu',← hv',← integral_sub hu hv]
  refine integral_congr_ae ?_
  filter_upwards [he] with σ hσ
  rw [hσ,Pi.sub_apply,hm,Cell.residual_eq,Cell.residual_eq]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Dual
end
