module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual.Truth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Predict.Origin
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Torus

/-! A coordinate permutation preserves each finite spin entropy. Reindex the bounded tests on the same exact sites, with the Haar product and the Gibbs law transported together. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Chart

open MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Stress.Fixed.Construction.Displacement.Report (Layer.cmi Layer.marginalEntropy)
open Equator.Window.Ramp
open White Dual
open LayerBridge.Exterior (read continuous_read)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {e : Site ≃ Site}

private theorem pull_base (e : Site ≃ Site) (A : Finset Site)
    {f : Pattern 2 A → ℝ} (hf : Measurable f) :
    (∫ p : Sample, f (read A (p.1 ∘ e)) ∂base) = ∫ p : Sample, f (read A p.1) ∂base := by
  let B := A.map e.toEmbedding
  let k : ↥A ≃ ↥B := Finset.equivMap e.toEmbedding A
  have hm : Measurable (fun u : Pattern 2 B => f (u ∘ k)) :=
    hf.comp (Measurable.of_eval fun i => measurable_pi_apply (k i))
  exact (base_integral hm).trans
    ((PhaseDiagram.integral_spinProduct_reindex k f).trans (base_integral hf).symm)

private theorem value_subset (h : MeasurePreserving (fun σ : SpinConfiguration 2 => σ ∘ e)
    ν.toMeasure ν.toMeasure) (A : Finset Site) :
    values same base (White.law ν 0) (truth A) ⊆
      values same base (White.law ν 0) (truth (A.map e.toEmbedding)) := by
  rintro t ⟨u,hu,rfl⟩
  let g (x : Sample) : Sample := (x.1 ∘ e,x.2)
  have hg : Measurable g := (h.measurable.comp measurable_fst).prodMk measurable_snd
  refine ⟨u.pull g hg,?_,?_⟩
  · intro x y hxy
    apply hu
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact hxy (.inl (e i)) ((mem_truth ..).mpr (Finset.mem_map.mpr ⟨i,hi,rfl⟩))
  obtain ⟨f,hf,hf'⟩ := truth_factor u.meas hu
  have hm := hf.comp (continuous_read A).measurable
  have he := (integral_map h.measurable.aemeasurable hm.aestronglyMeasurable).symm.trans
    (by rw [h.map_eq])
  have hd := pull_base e A hf.exp
  simp only [Test.value,Test.logMean,Test.pull,hf']
  exact congrArg₂ (· - ·) (((spin_integral 0 ν (hm.comp h.measurable)).trans he).trans
    (spin_integral 0 ν hm).symm) (congrArg Real.log hd)

theorem axes_entropy (hν : IsFreeBoundaryState betaChi ν)
    (h : MeasurePreserving (fun σ : SpinConfiguration 2 => σ ∘ e) ν.toMeasure ν.toMeasure)
    (h' : MeasurePreserving (fun σ : SpinConfiguration 2 => σ ∘ e.symm) ν.toMeasure ν.toMeasure)
    (A : Finset Site) : Layer.marginalEntropy ν (A.map e.toEmbedding) = Layer.marginalEntropy ν A := by
  have hv := value_subset h' (A.map e.toEmbedding)
  rw [Finset.map_map,show e.toEmbedding.trans e.symm.toEmbedding = Function.Embedding.refl _
    from Function.Embedding.ext (fun x => e.symm_apply_apply x),Finset.map_refl] at hv
  have he := Set.Subset.antisymm hv (value_subset h A)
  have hc := congrArg sSup he
  change cost same base (White.law ν 0) (truth (A.map e.toEmbedding)) =
    cost same base (White.law ν 0) (truth A) at hc
  rwa [truth_value _ hν,truth_value _ hν,neg_inj] at hc

theorem axes_cmi (hν : IsFreeBoundaryState betaChi ν)
    (h : MeasurePreserving (fun σ : SpinConfiguration 2 => σ ∘ e) ν.toMeasure ν.toMeasure)
    (h' : MeasurePreserving (fun σ : SpinConfiguration 2 => σ ∘ e.symm) ν.toMeasure ν.toMeasure)
    (J P Q : Finset Site) :
    Layer.cmi ν (J.map e.toEmbedding) (P.map e.toEmbedding) (Q.map e.toEmbedding) =
      Layer.cmi ν J P Q := by
  simp only [Layer.cmi,← Finset.map_union,axes_entropy hν h h']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Chart
end
