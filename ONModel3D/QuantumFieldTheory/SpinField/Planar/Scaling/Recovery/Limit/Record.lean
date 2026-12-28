module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Cell.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Limit.Approximation

/-! A fixed finite magnetic record can be appended to a weakly convergent
law. Other coordinates of the law may include marks that vary with the mesh.
The threshold condition concerns only its limiting field marginal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Limit

open Critical Filter MeasureTheory Cell
open scoped Topology

variable {b : ℕ → Cut} {j : ℕ}

def weight (b : ℕ → Cut) (j : ℕ) (ω : Field 2) : ℝ :=
  ∏ i : Fin j, |ω (b i.val).test - (b i.val).level|

theorem continuous_weight (b : ℕ → Cut) (j : ℕ) : Continuous (weight b j) :=
  continuous_finsetProd _ fun i _ => ((continuous_eval_const (b i.val).test).sub
    continuous_const).abs

theorem weight_nonneg (b : ℕ → Cut) (j : ℕ) (ω : Field 2) : 0 ≤ weight b j ω :=
  Finset.prod_nonneg fun _ _ => abs_nonneg _

theorem weight_pos {μ : FieldLaw 2} (hb : Generates μ b) (j : ℕ) :
    ∀ᵐ ω ∂μ.toMeasure, 0 < weight b j ω := by
  have h (i : ℕ) : ∀ᵐ ω ∂μ.toMeasure, ω (b i).test ≠ (b i).level := by
    rw [ae_iff]
    simpa only [not_not] using (hb.1 i).2
  filter_upwards [ae_all_iff.mpr h] with ω hw
  exact Finset.prod_pos fun i _ => abs_pos.mpr (sub_ne_zero.mpr (hw i.val))

theorem locally_constant {ω : Field 2} (h : 0 < weight b j ω) :
    read b j =ᶠ[𝓝 ω] fun _ => read b j ω := by
  have hh (i : Fin j) : ∀ᶠ η in 𝓝 ω, bits b η i.val = bits b ω i.val := by
    have e : ω (b i.val).test ≠ (b i.val).level := by
      intro he
      exact h.ne' (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [he,sub_self,abs_zero]))
    have ht := (continuous_eval_const (b i.val).test).tendsto ω
    rcases e.lt_or_gt with lt | gt
    · filter_upwards [ht.eventually_lt_const lt] with η hη
      simp [bits,lt,hη]
    filter_upwards [ht.eventually_const_lt gt] with η hη
    simp [bits,gt.not_gt,hη.not_gt]
  filter_upwards [eventually_all.mpr hh] with η hη
  exact funext hη

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {L : ProbabilityMeasure X} {F : X → Field 2}
    {ι : Type*} {l : Filter ι} {M : ι → ProbabilityMeasure X}

theorem integral (h : Tendsto M l (𝓝 L)) (hF : Continuous F) (hb : Generates (L.map F) b)
    {f : X → ℝ} (hf : Measurable f) (ha : ∀ x, 0 < weight b j (F x) → ContinuousAt f x)
    {C : ℝ} (hc : 0 ≤ C) (hC : ∀ x, ‖f x‖ ≤ C) :
    Tendsto (fun i => ∫ x, f x ∂(M i).toMeasure) l (𝓝 (∫ x, f x ∂L.toMeasure)) := by
  refine off_zero h ((continuous_weight b j).comp hF) (fun _ => weight_nonneg ..)
    ?_ hf ha hc hC
  exact ae_of_ae_map hF.measurable.aemeasurable (weight_pos hb j)

theorem joint (h : Tendsto M l (𝓝 L)) (hF : Continuous F) (hb : Generates (L.map F) b)
    (j : ℕ) :
    Tendsto (fun i => (M i).map fun x => (read b j (F x),x)) l
      (𝓝 (L.map fun x => (read b j (F x),x))) := by
  let A := fun x => (read b j (F x),x)
  have hA : Measurable A := ((measurable_read b j).comp hF.measurable).prodMk measurable_id
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun g => ?_
  have hg := g.continuous.measurable
  have e (P : ProbabilityMeasure X) :
      (∫ u, g u ∂(P.map A).toMeasure) = ∫ x, g (A x) ∂P.toMeasure :=
    integral_map hA.aemeasurable hg.aestronglyMeasurable
  change Tendsto (fun i => ∫ u, g u ∂((M i).map A).toMeasure) l
    (𝓝 (∫ u, g u ∂(L.map A).toMeasure))
  simp only [e]
  refine integral h hF hb (hg.comp hA) (j := j) ?_ (norm_nonneg g) (fun x => g.norm_coe_le_norm _)
  intro x hx
  have hc : ContinuousAt (read b j) (F x) := (locally_constant hx).continuousAt
  exact g.continuous.continuousAt.comp ((hc.comp hF.continuousAt).prodMk continuousAt_id)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Limit
end
