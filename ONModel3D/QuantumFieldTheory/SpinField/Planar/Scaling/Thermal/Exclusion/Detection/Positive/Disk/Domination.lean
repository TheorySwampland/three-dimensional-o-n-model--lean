module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Orbit

/-! Localize squared norms to arbitrary measurable sets of exterior
parameters. A uniform estimate on these masses yields bounded
approximations by truncating on a single bad set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Domination

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ : Measure Ω}

def mass (v : Lp E 2 μ) (s : Set Ω) : ℝ := ∫ z in s, ‖v z‖^2 ∂μ

omit [InnerProductSpace ℝ E] in
theorem nonneg (v : Lp E 2 μ) (s : Set Ω) : 0 ≤ mass v s :=
  integral_nonneg fun _ => sq_nonneg _

theorem bound (v : Lp E 2 μ) (s : Set Ω) : mass v s ≤ ‖v‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]
  exact setIntegral_le_integral ((Lp.memLp v).norm.integrable_sq)
    (.of_forall fun _ => sq_nonneg _)

theorem estimate (v u w : Lp E 2 μ) {C : ℝ} (hu : ∀ᵐ z ∂μ, ‖u z‖ ≤ C * ‖w z‖)
    (s : Set Ω) :
    mass v s ≤ 2 * ‖v-u‖^2 + 2 * C^2 * mass w s := by
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left (bound (v-u) s)
    (by norm_num : (0:ℝ) ≤ 2)) _)
  unfold mass
  rw [← integral_const_mul,← integral_const_mul,← integral_add]
  · refine integral_mono_ae (Lp.memLp v).norm.integrable_sq.integrableOn
      (((Lp.memLp (v-u)).norm.integrable_sq.integrableOn.const_mul _).add
        ((Lp.memLp w).norm.integrable_sq.integrableOn.const_mul _)) ?_
    filter_upwards [ae_restrict_of_ae hu,ae_restrict_of_ae (Lp.coeFn_sub v u)] with z hz he
    rw [he,Pi.sub_apply]
    have hv := (norm_le_insert' (v z) (u z)).trans (add_le_add hz le_rfl)
    refine (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans ?_
    nlinarith only [sq_nonneg (‖v z-u z‖ - C * ‖w z‖)]
  · exact (Lp.memLp (v-u)).norm.integrable_sq.integrableOn.const_mul _
  · exact (Lp.memLp w).norm.integrable_sq.integrableOn.const_mul _

theorem truncate (v w : Lp E 2 μ) {C ε : ℝ} (hc : 0 ≤ C)
    (he : ∀ s : Set Ω, MeasurableSet s → mass v s ≤ ε + C * mass w s) :
    ∃ u : Lp E 2 μ, ‖v-u‖^2 ≤ 2*ε ∧ ∀ᵐ z ∂μ, ‖u z‖ ≤ Real.sqrt (2*C) * ‖w z‖ := by
  let s := {z : Ω | Real.sqrt (2*C) * ‖w z‖ < ‖v z‖}
  have hs : MeasurableSet s := measurableSet_lt
    (measurable_const.mul (Lp.stronglyMeasurable w).norm.measurable)
      (Lp.stronglyMeasurable v).norm.measurable
  have h : 2*C * mass w s ≤ mass v s := by
    rw [mass,mass,← integral_const_mul]
    refine integral_mono_ae ((Lp.memLp w).norm.integrable_sq.integrableOn.const_mul _)
      (Lp.memLp v).norm.integrable_sq.integrableOn ?_
    filter_upwards [ae_restrict_mem hs] with z hz
    have ha := pow_le_pow_left₀ (by positivity : 0 ≤ Real.sqrt (2*C) * ‖w z‖)
      (le_of_lt (show Real.sqrt (2*C) * ‖w z‖ < ‖v z‖ from hz)) 2
    rwa [mul_pow,Real.sq_sqrt (by positivity)] at ha
  let u := ((Lp.memLp v).indicator hs.compl.nullMeasurableSet).toLp _
  have hu : ⇑u =ᵐ[μ] sᶜ.indicator v := MemLp.coeFn_toLp _
  refine ⟨u,?_,?_⟩
  · have hd : ‖v-u‖^2 = mass v s := by
      rw [← real_inner_self_eq_norm_sq,L2.inner_def,mass,← integral_indicator hs]
      refine integral_congr_ae ?_
      filter_upwards [hu,Lp.coeFn_sub v u] with z hz hv
      rw [real_inner_self_eq_norm_sq,hv,Pi.sub_apply,hz]
      by_cases hm : z ∈ s <;> simp [hm]
    rw [hd]
    linarith only [he s hs,h]
  filter_upwards [hu] with z hz
  rw [hz]
  by_cases hm : z ∈ s
  · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hm),norm_zero]
    positivity
  rw [Set.indicator_of_mem (show z ∈ sᶜ from hm)]
  exact le_of_not_gt hm

end Domination

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
