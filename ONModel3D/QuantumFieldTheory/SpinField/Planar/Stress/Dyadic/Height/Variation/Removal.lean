module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Endpoint.Removal

/-! # Physical deletion from a two-window variation bound

The selected tuple is read in one finite spin window. All extra
channels use only the other window. No common root or ordering of the
surviving labels is needed beyond their embedding. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram

open Posterior Height.Endpoint

variable (N : Nets) (W : Grid.Window) (ν : Grid.Law) (r : ℕ)
    (ω : Sample) (k : Label) {n : ℕ}

theorem removal_variation_tv (a : Bool) (S T : Finset Label) (s : ↥S) (t : ↥T)
    (e : ↥T ↪ ↥S) (he : ∀ j, (e j).val = j.val) (q : Fin n → ↥T)
    {A B : Finset Site} (hq : ∀ u, N.footprint r ω (q u) ⊆ A)
    (hx : ∀ j ∈ S, j ∉ T → N.footprint r ω j ⊆ B)
    {E : ℝ} (h : (∫ η, tv ν ((N.family W ν r ω k a T).signal
      (Height.level N.k N.D η)) A B ∂Height.law.toMeasure) ≤ E)
    (b : Fin n → Axis) :
    (∫ η, Trim.variation (N.layerRow W ν r ω k a S s η)
      (N.layerRow W ν r ω k a T t η) e ν q b ∂Height.law.toMeasure) ≤ E := by
  refine Trim.mean_variation_tv Height.law.toMeasure ν e
    (N.layer_plan W ν r ω k a S s (N.depth k.1))
    (N.layer_plan W ν r ω k a T t (N.depth k.1)) ?_ q b ?_ (A := A) (B := B) ?_ ?_ h
  · intro η j c
    simp only [layerRow,profileRow,family,he]
  · intro η
    funext σ j c
    simp only [Cluster.tuple,Posterior.record,layerRow,profileRow,family,Function.comp_apply,he]
  · intro η σ τ hy
    exact funext fun u => N.record_support W ν r ω k a T t (q u) (Height.level N.k N.D η)
      (b u) (hq u) hy
  · intro η j hj c σ τ hy
    have hv : j.val ∉ T := fun hT => hj ⟨⟨j.val,hT⟩,Subtype.ext (he _)⟩
    have hs := (N.family_support W ν r ω k a S j (Height.level N.k N.D η)).1 c
    exact hs fun i hi => hy i (hx j j.property hv hi)

theorem layer_variation_tv (s : ↥(N.enlarged ω k)) (t : ↥(N.patch ω k))
    (q : Fin n → ↥(N.patch ω k)) {A B : Finset Site}
    (hq : ∀ u, N.footprint r ω (q u) ⊆ A) (hk : N.footprint r ω k ⊆ B)
    {E : ℝ} (h : (∫ η, tv ν ((N.family W ν r ω k (!k.1) (N.patch ω k)).signal
      (Height.level N.k N.D η)) A B ∂Height.law.toMeasure) ≤ E)
    (b : Fin n → Axis) :
    (∫ η, Trim.variation (N.layerRow W ν r ω k (!k.1) (N.enlarged ω k) s η)
      (N.layerRow W ν r ω k (!k.1) (N.patch ω k) t η) (N.oldEntry ω k) ν q b
        ∂Height.law.toMeasure) ≤ E := by
  refine N.removal_variation_tv W ν r ω k (!k.1) _ _ s t (N.oldEntry ω k)
    (fun _ => rfl) q hq ?_ h b
  intro j hj hx
  rwa [Finset.eq_of_mem_insert_of_notMem hj hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
