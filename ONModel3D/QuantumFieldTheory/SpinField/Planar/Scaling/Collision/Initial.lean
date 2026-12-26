module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Continuity
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Deficit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Reconstruction
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Marginal
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Growth
import Mathlib.Tactic.FieldSimp

/-! Start in a fixed probe unit. A subsequent constant rescaling changes
neither the power ratio nor the strict sign of the fourth cumulant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}

private theorem box_bound (hν : IsFreeBoundaryState betaChi ν) (a : Spacing) :
    (varianceUnit ν (Mesh.input_of_free hν).positive.twoPoint_nonneg a).val ^ 2 *
      (boxSum ν (meshRadius a) / (meshRadius a : ℝ) ^ 3) ≤ 2 ^ 6 := by
  let hg := (Mesh.input_of_free hν).positive.twoPoint_nonneg
  have hn := Nat.cast_pos (α := ℝ) |>.mpr (meshRadius_pos a)
  have ha : 0 < a.val := a.property
  have hi := amplitude_sq_mul hg (meshRadius_pos a)
  rw [← cell_volume_mul_unit hg a, ← Threshold.boxSum_eq] at hi
  calc
    _ = ((meshRadius a : ℝ)⁻¹ / a.val) ^ 6 *
        ((a.val ^ 3 * (varianceUnit ν hg a).val) ^ 2 *
          ((meshRadius a : ℝ) ^ 3 * boxSum ν (meshRadius a))) := by
      field_simp
    _ ≤ _ := by
      rw [hi, mul_one]
      exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ ha).mpr (inv_meshRadius_le a)) _

private theorem probe_regular (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    {p : RealTest} (hp : p ≠ 0) (hl : 1 / 2 < Δ) (hu : Δ ≤ 3 / 4)
    (hr : ∀ r : Spacing, Tendsto (fun a => probeNorm ν S p (Dilation.mesh r a) /
      probeNorm ν S p a) atBot (𝓝 (r.val ^ Δ))) : Regular ν (probeUnit ν S p) Δ := by
  have hb := probe_pos hν hS hp
  refine ⟨hν, hl, hu, ?_, ?_, ?_⟩
  · have hc := continuous_probeNorm ν hS p
    filter_upwards [hb] with a ha
    refine (hc.continuousAt.inv₀ ha.ne').congr ?_
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds ha)] with b h
    simp only [Pi.inv_apply, probeUnit, dite_eq_left (show 0 < probeNorm ν S p b from h)]
  · intro r
    rw [Real.rpow_neg r.property.le]
    refine ((hr r).inv₀ (Real.rpow_pos_of_pos r.property Δ).ne').congr' ?_
    filter_upwards [hb, (Dilation.tendsto_mesh r).eventually hb] with a ha hma
    simp only [probeUnit, dite_eq_left ha, dite_eq_left hma, inv_div, inv_div_inv]
  · obtain ⟨L, _, hL, _, hc⟩ := probe_comparable hν hS hp
    refine ⟨2 ^ 6 / L ^ 2, by positivity, ?_⟩
    filter_upwards [hc, hb] with a ha hba
    have hz : (probeUnit ν S p a).val * L ≤
        (varianceUnit ν (Mesh.input_of_free hν).positive.twoPoint_nonneg a).val := by
      simp only [probeUnit, dite_eq_left hba]
      rw [inv_mul_le_iff₀ hba, mul_comm]
      exact ha.1
    rw [le_div_iff₀ (sq_pos_of_pos hL), mul_right_comm, ← mul_pow]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (mul_pos (probeUnit ν S p a).property hL).le hz 2)
      (div_nonneg (Threshold.boxSum_pos hν _).le (by positivity))).trans (box_bound hν a)

theorem exists_input (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : HasFullLimit ν S) : ∃ z μ Δ, Input ν S z μ Δ := by
  obtain ⟨μ, M, W, Δ, hl, hn, _, hd, hu, hs, hr, hm, hc, hw, _⟩ :=
    scaling_of_full_limit ν S hν hS plateau plateau_ne_zero hf
  exact ⟨_, μ, Δ, probe_regular hν hS plateau_ne_zero hd hu hr, hS, hl, hn, hm, hs,
    ⟨M, W, hw⟩, fun e he f hq => (hc e he f hq).2.1⟩

def adjust (c : Spacing) (z : UnitFn) : UnitFn :=
  fun a => ⟨c.val * (z a).val, mul_pos c.property (z a).property⟩

theorem Regular.adjust (h : Regular ν z Δ) (c : Spacing) : Regular ν (Collision.adjust c z) Δ := by
  refine ⟨h.free, h.lower, h.upper, ?_, ?_, ?_⟩
  · exact h.continuous.mono fun _ ha => continuousAt_const.mul ha
  · intro r
    exact (h.ratio r).congr fun _ => (mul_div_mul_left _ _ c.property.ne').symm
  · obtain ⟨C, hC, hbound⟩ := h.bound
    refine ⟨c.val ^ 2 * C, mul_pos (sq_pos_of_pos c.property) hC, ?_⟩
    filter_upwards [hbound] with a ha
    simp only [Collision.adjust, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left ha (sq_nonneg _)

private theorem scales_adjust (hs : Scales μ Δ) (c : Spacing) :
    Scales (μ.map (fun ω => c.val • ω)) Δ := by
  intro r
  have hp : Continuous (fun ω : Field 2 => ω.comp (Dilation.pull r)) :=
    ((Dilation.pull r).precomp ℝ).continuous
  have h : μ.map (fun ω => ω.comp (Dilation.pull r)) =
      μ.map (fun ω => r.val ^ (Δ - 3) • ω) := hs r
  have he := congrArg (fun ρ : FieldLaw 2 =>
    (ρ.map (fun ω => c.val • ω)).toMeasure) h
  apply ProbabilityMeasure.toMeasure_injective
  change ((μ.map (fun ω => c.val • ω)).map (fun ω => ω.comp (Dilation.pull r))).toMeasure = _
  simp only [ProbabilityMeasure.toMeasure_map, Measure.map_map hp.measurable
    (continuous_const_smul _).measurable, Measure.map_map (continuous_const_smul _).measurable
    hp.measurable, Measure.map_map (continuous_const_smul _).measurable
    (continuous_const_smul _).measurable, Function.comp_def, smul_smul] at he ⊢
  rw [mul_comm c.val] at he
  exact he

theorem Input.adjust (h : Input ν S z μ Δ) (c : Spacing) :
    Input ν S (Collision.adjust c z) (μ.map fun ω => c.val • ω) Δ := by
  have he : law ν S (Collision.adjust c z) = fun a => (law ν S z a).map (fun ω => c.val • ω) := by
    funext a
    rw [law_change ν h.raw z]
    simp only [Collision.adjust, mul_div_cancel_right₀ _ (z a).property.ne']
  have hn := nondegenerate_map_smul h.nondegenerate c.property
  have hk (e : SpinSpace 2) (he : ‖e‖ = 1) (f : Fin 4 → RealTest) (hf : IsQuartet f) :
      fourthCumulant (μ.map fun ω => c.val • ω) e f < 0 := by
    rw [fourthCumulant_map_smul]
    exact mul_neg_of_pos_of_neg (pow_pos c.property _) (h.strict e he f hf)
  refine ⟨h.toRegular.adjust c, h.raw, ?_, hn, ?_, scales_adjust h.scales c, ?_, hk⟩
  · rw [he]
    refine ⟨ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h.limit.1
      (continuous_const_smul _), fun n f => ?_⟩
    obtain ⟨hi, hj, ht⟩ := h.limit.2 n f
    refine ⟨integrable_map_smul μ _ _ hi, fun a => integrable_map_smul _ _ _ (hj a), ?_⟩
    simpa only [mixedMoment_map_smul] using ht.const_mul (c.val ^ n)
  · exact marginal_of_fourth_ne hn (hk (EuclideanSpace.single (0 : Fin 2) 1)
      ((PiLp.norm_single 2 (β := fun _ : Fin 2 => ℝ) 0 1).trans norm_one)
      (fun _ => plateau) (fun _ => ⟨plateau_ne_zero, plateau_nonneg⟩)).ne
  · obtain ⟨M, W, hw⟩ := h.reconstructs
    exact ⟨_, _, reconstructs_smul hw c⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
end
