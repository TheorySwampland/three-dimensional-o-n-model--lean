module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.NewtonSpace
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic

/-! Integrals over the space as integrals over a plane and a line, and the integral of the
inverse square of the distance to an axis over a ring, plateau/tube.md, (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube.Trial

open MeasureTheory Set
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)

/-- The first two coordinates and the third one. -/
def split (x : Space) : (ℝ × ℝ) × ℝ := ((x 0, x 1), x 2)

theorem split_preserving : MeasurePreserving split := by
  have h1 : MeasurePreserving (fun x : Space => x.ofLp) := PiLp.volume_preserving_ofLp (Fin 3)
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have h3 := (MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)
  have h4 : MeasurePreserving (Prod.swap : ℝ × (ℝ × ℝ) → (ℝ × ℝ) × ℝ) := Measure.measurePreserving_swap
  have h5 := h4.comp (h3.comp (h2.comp h1))
  exact h5

/-- A product of a function of the plane and one of the line. -/
theorem integrable_split {F : ℝ × ℝ → ℝ} {G : ℝ → ℝ} (hF : Integrable F) (hG : Integrable G) :
    Integrable fun x : Space => F (x 0, x 1) * G (x 2) :=
  split_preserving.integrable_comp_of_integrable (hF.mul_prod hG)

theorem integral_split {F : ℝ × ℝ → ℝ} {G : ℝ → ℝ} (hF : Integrable F) (hG : Integrable G) :
    ∫ x : Space, F (x 0, x 1) * G (x 2) = (∫ p, F p) * ∫ t, G t := by
  have h1 := (hF.mul_prod hG).aestronglyMeasurable
  have h2 : AEStronglyMeasurable (fun z : (ℝ × ℝ) × ℝ => F z.1 * G z.2)
      (Measure.map split volume) := by
    rw [split_preserving.map_eq]
    exact h1
  have h3 := integral_map split_preserving.measurable.aemeasurable h2
  rw [split_preserving.map_eq] at h3
  exact h3.symm.trans (integral_prod_mul F G)

/-- The inverse square of the distance to the origin on a ring. -/
def ring (α β : ℝ) : ℝ × ℝ → ℝ :=
  {p | α ^ 2 < p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < β ^ 2}.indicator fun p => (p.1 ^ 2 + p.2 ^ 2)⁻¹

theorem measurableSet_ring (α β : ℝ) :
    MeasurableSet {p : ℝ × ℝ | α ^ 2 < p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < β ^ 2} :=
by
  have h : Measurable fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2 := by fun_prop
  exact (measurableSet_lt measurable_const h).inter (measurableSet_lt h measurable_const)

theorem ring_nonneg (α β : ℝ) (p : ℝ × ℝ) : 0 ≤ ring α β p :=
  indicator_nonneg (fun p _ => inv_nonneg.mpr (by positivity)) p

theorem integrable_ring {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) : Integrable (ring α β) := by
  have hs : {p : ℝ × ℝ | α ^ 2 < p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < β ^ 2} ⊆
      Icc (-β) β ×ˢ Icc (-β) β := by
    rintro p ⟨-, hp⟩
    have h1 : |p.1| ≤ β := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.2]) hβ
    have h2 : |p.2| ≤ β := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.1]) hβ
    exact ⟨abs_le.mp h1, abs_le.mp h2⟩
  refine (integrable_indicator_iff (measurableSet_ring α β)).mpr ?_
  refine Measure.integrableOn_of_bounded (M := (α ^ 2)⁻¹)
    (((isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne) |> fun h => ne_top_of_le_ne_top h
      (measure_mono hs)) (by fun_prop) ?_
  filter_upwards [ae_restrict_mem (measurableSet_ring α β)] with p hp
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact inv_anti₀ (by positivity) hp.1.le

/-- The integral over a ring. -/
theorem integral_ring {α β : ℝ} (hα : 0 < α) (h : α ≤ β) :
    ∫ p, ring α β p = 2 * Real.pi * Real.log (β / α) := by
  have hβ : 0 < β := hα.trans_le h
  let g (r : ℝ) : ℝ := (Ioo α β).indicator (fun r => r⁻¹) r
  have h1 : ∫ p in polarCoord.target, p.1 • ring α β (polarCoord.symm p) =
      ∫ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi, g p.1 * 1 := by
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
    have h0 : (0:ℝ) < p.1 := hp.1
    have h2 : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq p.2]
    have h3 : (α ^ 2 < p.1 ^ 2 ∧ p.1 ^ 2 < β ^ 2) ↔ p.1 ∈ Ioo α β := by
      rw [sq_lt_sq₀ hα.le h0.le, sq_lt_sq₀ h0.le hβ.le]
      rfl
    simp only [polarCoord_symm_apply, ring, g, smul_eq_mul, mul_one]
    by_cases hr : p.1 ∈ Ioo α β
    · rw [indicator_of_mem hr, indicator_of_mem (by
        simp only [mem_ofPred_eq, h2]
        exact h3.mpr hr)]
      simp only [h2]
      field_simp
    · rw [indicator_of_notMem hr, indicator_of_notMem (by
        simp only [mem_ofPred_eq, h2]
        exact fun h4 => hr (h3.mp h4)), mul_zero]
  rw [← integral_comp_polarCoord_symm, h1]
  have h4 := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) g
    (fun _ => (1:ℝ)) (Ioi 0) (Ioo (-Real.pi) Real.pi)
  refine h4.trans ?_
  have h5 : ∫ r in Ioi (0:ℝ), g r = Real.log (β / α) := by
    simp only [g]
    have h7 : Ioi (0:ℝ) ∩ Ioo α β = Ioo α β := inter_eq_right.mpr fun r (hr : r ∈ Ioo α β) => hα.trans hr.1
    rw [setIntegral_indicator measurableSet_Ioo, h7,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h, integral_inv_of_pos hα hβ]
  have h6 : ∫ _t in Ioo (-Real.pi) Real.pi, (1:ℝ) = 2 * Real.pi := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
    ring
  rw [h5, h6]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube.Trial
end
