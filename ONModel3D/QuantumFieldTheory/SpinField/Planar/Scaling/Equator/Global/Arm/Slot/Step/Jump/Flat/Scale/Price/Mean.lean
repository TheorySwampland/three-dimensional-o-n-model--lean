module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

/-! An upper limit for signed angular integrals. Raising each
integrand to the proposed ceiling turns a pointwise upper limit into
ordinary convergence with a bounded integrable majorant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Price

open MeasureTheory Filter Real Set
open scoped Topology

theorem upper {p k C c D : ℝ} (hp : p ≤ k)
    (f : ℝ → ℝ → ℝ → ℝ)
    (hm : ∀ P, Measurable (Function.uncurry (f P)))
    (hb : ∀ᶠ P in atTop, ∀ b ∈ Ioo p k, ∀ t ∈ Ioo (1/10:ℝ) (1/5), |f P b t| ≤ C)
    (hl : ∀ b ∈ Ioo p k, ∀ t ∈ Ioo (1/10:ℝ) (1/5), ∀ ε : ℝ, 0 < ε →
      ∀ᶠ P in atTop, f P b t ≤ c + ε)
    (hd : ∀ᶠ P in atTop, D ≤ ∫ b in Ioo p k, ∫ t in Ioo (1/10:ℝ) (1/5), f P b t) :
    D ≤ (k-p) * (1/10) * c := by
  let μ := volume.restrict (Ioo p k)
  let ν := volume.restrict (Ioo (1/10:ℝ) (1/5))
  let ρ := μ.prod ν
  let g (P : ℝ) (w : ℝ × ℝ) := max c (f P w.1 w.2)
  have hu : ∀ᵐ w ∂ρ, w.1 ∈ Ioo p k ∧ w.2 ∈ Ioo (1/10:ℝ) (1/5) := by
    unfold ρ μ ν
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  have hm' (P : ℝ) : Measurable (g P) := measurable_const.max (hm P)
  have hg : ∀ᶠ P in atTop, ∀ᵐ w ∂ρ, ‖g P w‖ ≤ max |c| C := by
    filter_upwards [hb] with P hP
    filter_upwards [hu] with w hw
    unfold g
    rw [Real.norm_eq_abs]
    rcases max_choice c (f P w.1 w.2) with h|h
    · rw [h]; exact le_max_left _ _
    rw [h]
    exact (hP _ hw.1 _ hw.2).trans (le_max_right _ _)
  have hf : Tendsto (fun P => ∫ w, g P w ∂ρ) atTop (𝓝 (∫ _ : ℝ × ℝ, c ∂ρ)) := by
    refine tendsto_integral_filter_of_norm_le_const
      (.of_forall fun P => (hm' P).aestronglyMeasurable) ⟨_,hg⟩ ?_
    filter_upwards [hu] with w hw
    apply tendsto_order.mpr
    constructor
    · intro d h
      exact .of_forall fun _ => h.trans_le (le_max_left _ _)
    intro d h
    filter_upwards [hl _ hw.1 _ hw.2 _ (half_pos (sub_pos.mpr h))] with P hP
    exact max_lt h (by linarith only [hP,h])
  have hbound : D ≤ ∫ _ : ℝ × ℝ, c ∂ρ := by
    apply ge_of_tendsto hf
    filter_upwards [hd,hb,hg] with P hD hB hG
    have hi : Integrable (Function.uncurry (f P)) ρ := by
      refine Integrable.of_bound (hm P).aestronglyMeasurable C ?_
      filter_upwards [hu] with w hw
      exact (Real.norm_eq_abs _).trans_le (hB _ hw.1 _ hw.2)
    have hj : Integrable (g P) ρ := Integrable.of_bound (hm' P).aestronglyMeasurable _ hG
    exact (hD.trans_eq (integral_prod _ hi).symm).trans
      (integral_mono hi hj fun _ => le_max_right _ _)
  unfold ρ μ ν at hbound
  rw [integral_const,smul_eq_mul,Measure.prod_restrict,measureReal_restrict_apply_univ,
    measureReal_prod_prod,Real.volume_real_Ioo,Real.volume_real_Ioo,
    max_eq_left (sub_nonneg.mpr hp)] at hbound
  norm_num at hbound
  exact hbound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Price
end
