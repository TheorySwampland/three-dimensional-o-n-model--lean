module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Positive.Heated
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Pull
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace

/-! A change of mesh by a factor tending to one preserves any weak
limit, provided both sequences converge. Temperature and magnetic
multiplier can vary together along the sequence. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Length (Band input)
open Equator.Orbit (pullLaw tendsto_pullLaw_above)
open scoped Topology

variable {S : LatticeFamily} {P Q : FieldLaw 2} {a d z r : ℕ → Spacing}
    {b : ℕ → Band} {D : ℝ}

private theorem law_dilate (ν : ProbabilityMeasure (SpinConfiguration 2)) (hS : IsRawField S)
    (a z r : Spacing) :
    law ν S (fun _ => z) (Dilation.mesh r a) =
      (pullLaw r (law ν S (fun _ => z) a)).map (fun ω => r.val ^ 3 • ω) := by
  have hc : Continuous (fun ω : Field 2 => ω.comp (Dilation.pull r)) :=
    ((Dilation.pull r).precomp ℝ).continuous
  apply ProbabilityMeasure.toMeasure_injective
  simp only [law, pullLaw, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (continuous_const_smul _).measurable hc.measurable,
    Measure.map_map ((continuous_const_smul _).comp hc).measurable
      ((lattice_scaled hS (fun _ => z)) a).1]
  refine congrArg (fun f => ν.toMeasure.map f) ?_
  funext σ
  apply ContinuousLinearMap.ext
  intro f
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul,
    Dilation.raw hS, mul_left_comm]

private theorem mesh_above (hS : IsRawField S)
    (hl : Tendsto (fun i => law (XY.freeState (b i)) S (fun _ => z i) (a i)) atTop (𝓝 P))
    (hr : ∀ i, 1 ≤ (r i).val) (ht : Tendsto (fun i => (r i).val) atTop (𝓝 1)) :
    Tendsto (fun i => law (XY.freeState (b i)) S (fun _ => z i) (Dilation.mesh (r i) (a i)))
      atTop (𝓝 P) := by
  have hw := tendsto_map_smul (tendsto_pullLaw_above hl hr ht) (ht.pow 3)
  have hid : P.map (fun ω => ω) = P := ProbabilityMeasure.toMeasure_injective Measure.map_id
  simp only [one_pow, one_smul, hid] at hw
  simp_rw [law_dilate _ hS]
  exact hw

/-- Identify the two limits by transporting both meshes to their
larger value. This only uses dilation towards coarser meshes. -/
theorem same_mesh_limit (hS : IsRawField S)
    (hl : Tendsto (fun i => law (XY.freeState (b i)) S (fun _ => z i) (a i)) atTop (𝓝 P))
    (hm : Tendsto (fun i => law (XY.freeState (b i)) S (fun _ => z i) (d i)) atTop (𝓝 Q))
    (ht : Tendsto (fun i => (d i).val / (a i).val) atTop (𝓝 1)) : P = Q := by
  have := OrderedPhase.fieldLaw_t2Space 2
  let v i : Spacing := ⟨max 1 ((d i).val / (a i).val), one_pos.trans_le (le_max_left ..)⟩
  let w i : Spacing := ⟨max 1 ((a i).val / (d i).val), one_pos.trans_le (le_max_left ..)⟩
  have hv : Tendsto (fun i => (v i).val) atTop (𝓝 1) := by
    simpa only [max_self] using (tendsto_const_nhds (x := (1:ℝ))).max ht

  have hw : Tendsto (fun i => (w i).val) atTop (𝓝 1) := by
    simpa only [inv_one, inv_div, max_self] using
      (tendsto_const_nhds (x := (1:ℝ))).max (ht.inv₀ one_ne_zero)
  refine tendsto_nhds_unique_of_eventuallyEq
    (mesh_above (r := v) hS hl (fun _ => le_max_left ..) hv)
    (mesh_above (r := w) hS hm (fun _ => le_max_left ..) hw) (Eventually.of_forall fun i => ?_)
  apply congrArg (law _ S (fun _ => z i))
  apply Subtype.ext
  simp only [Dilation.mesh, v, w, max_mul_of_nonneg _ _ (a i).property.le,
    max_mul_of_nonneg _ _ (d i).property.le, div_mul_cancel₀ _ (a i).property.ne',
    div_mul_cancel₀ _ (d i).property.ne', one_mul, max_comm]

/-- Boundedness relative to the box unit gives a common subsequence
for the field and all moments before identification of its limit. -/
theorem extract_of_box (hS : IsRawField S)
    (hb : BoxBound (fun i => XY.freeState (b i)) a (fun i _ => z i) D) :
    ∃ (k : ℕ → ℕ) (Y : FieldLaw 2), StrictMono k ∧
      HasFieldLimit atTop
        (fun i => law (XY.freeState (b (k i))) S (fun _ => z (k i)) (a (k i))) Y := by
  let w i := varianceUnit _ (input (b i)).positive.twoPoint_nonneg
  let f (i : ℕ) := (z i).val / (w i (a i)).val
  have hf : ∀ᶠ i in atTop, f i ∈ Set.Icc 0 (Real.sqrt D) := by
    filter_upwards [hb] with i hi
    refine ⟨(div_pos (z i).property (w i (a i)).property).le, Real.le_sqrt_of_sq_le ?_⟩
    unfold f
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos (w i (a i)).property)]
    exact hi.choose_spec

  obtain ⟨q, _, k, hk, hq⟩ := isCompact_Icc.tendsto_subseq' hf.frequently
  obtain ⟨l, Y, hl, hY⟩ := box_subseq hS (fun j => input (b (k j))) (a ∘ k)
  refine ⟨k ∘ l, Y.map (fun ω => q • ω), hk.comp hl, ?_⟩
  have he (i : ℕ) := law_change (XY.freeState (b (k (l i)))) hS
    (w (k (l i))) (fun _ => z (k (l i))) (a (k (l i)))
  rw [show (fun i => law (XY.freeState (b ((k ∘ l) i))) S
      (fun _ => z ((k ∘ l) i)) (a ((k ∘ l) i))) = _ from funext he]
  exact fieldLimit_map_smul hY (hq.comp hl.tendsto_atTop)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
