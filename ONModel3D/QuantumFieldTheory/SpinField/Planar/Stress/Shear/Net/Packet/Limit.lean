module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Packet.Cut
import Mathlib.Analysis.Real.Sqrt

/-! The two cutoff indices can go to infinity independently.
Convergence of the off-diagonal inner products makes the truncated
vectors Cauchy and identifies their limiting Gram form. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Packet

open Filter MeasureTheory
open scoped Topology RealInnerProductSpace

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]
  {f : X → E} {g : Y → E}
variable [CompleteSpace E]

def approx (μ : Measure X) [SigmaFinite μ] (f : X → E) (n : ℕ) : E :=
  ∫ x, cut μ f n x ∂μ

def value (μ : Measure X) [SigmaFinite μ] (f : X → E) : E :=
  limUnder atTop (approx μ f)

theorem inner_limit (hf : StronglyMeasurable f) (hg : StronglyMeasurable g)
    (hi : Integrable (gram f g) (μ.prod ν)) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {m n : ι → ℕ} (hm : Tendsto m l atTop) (hn : Tendsto n l atTop) :
    Tendsto (fun j => ⟪approx μ f (m j),approx ν g (n j)⟫) l
      (𝓝 (∫ p, gram f g p ∂μ.prod ν)) := by
  simp only [approx, inner_eq (cut_integrable hf _) (cut_integrable hg _)]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun p => ‖gram f g p‖) _ _ hi.norm
  · refine Eventually.of_forall fun p => ?_
    apply tendsto_const_nhds.congr'
    filter_upwards [hm.eventually (cut_eventually μ f p.1),
      hn.eventually (cut_eventually ν g p.2)] with i hm' hn'
    rw [gram, gram, hm', hn']
  · exact Eventually.of_forall fun _ =>
      (gram_integrable (cut_integrable hf _) (cut_integrable hg _)).aestronglyMeasurable
  · exact Eventually.of_forall fun _ => Eventually.of_forall (cut_le μ ν f g _ _)

theorem cauchy (hf : StronglyMeasurable f) (hi : Integrable (gram f f) (μ.prod μ)) :
    CauchySeq (approx μ f) := by
  rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
  have h₁ : Tendsto (@Prod.fst ℕ ℕ) (atTop ×ˢ atTop) atTop := tendsto_fst
  have h₂ : Tendsto (@Prod.snd ℕ ℕ) (atTop ×ˢ atTop) atTop := tendsto_snd
  have hu := inner_limit hf hf hi h₁ h₁
  have hv := inner_limit hf hf hi h₂ h₂
  have hw := inner_limit hf hf hi h₁ h₂
  have hs := (hu.add hv).sub (hw.const_mul 2)
  rw [← two_mul, sub_self] at hs
  have ht := hs.sqrt
  rw [Real.sqrt_zero] at ht
  apply ht.congr
  intro p
  simp only [dist_eq_norm, real_inner_self_eq_norm_sq]
  rw [add_sub_right_comm, ← norm_sub_sq_real, Real.sqrt_sq (norm_nonneg _)]

theorem approx_limit (hf : StronglyMeasurable f) (hi : Integrable (gram f f) (μ.prod μ)) :
    Tendsto (approx μ f) atTop (𝓝 (value μ f)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (cauchy hf hi))

theorem inner_value (hf : StronglyMeasurable f) (hg : StronglyMeasurable g)
    (hf' : Integrable (gram f f) (μ.prod μ)) (hg' : Integrable (gram g g) (ν.prod ν))
    (hi : Integrable (gram f g) (μ.prod ν)) :
    ⟪value μ f,value ν g⟫ = ∫ p, gram f g p ∂μ.prod ν :=
  tendsto_nhds_unique ((approx_limit hf hf').inner (approx_limit hg hg'))
    (inner_limit hf hg hi tendsto_id tendsto_id)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Packet
end
