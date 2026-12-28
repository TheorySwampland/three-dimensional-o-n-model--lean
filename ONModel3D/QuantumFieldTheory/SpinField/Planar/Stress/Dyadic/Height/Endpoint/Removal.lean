module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Endpoint.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Endpoint.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Budget

/-! # Variation of the old rows after adding the marked sensor

The endpoint is the part of the physical box outside the guard region.
It is enough that the selected rows are supported there. No geometric
condition is needed on the chosen reference labels of the two tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram

open Posterior NonGaussian

variable (N : Nets) (W : Grid.Window) (ν : Grid.Law) (r : ℕ)
    (ω : Sample) (k : Label) {n : ℕ}

theorem removal_variation (a : Bool) (S T : Finset Label) (s : ↥S) (t : ↥T)
    (e : ↥T ↪ ↥S) (he : ∀ j, (e j).val = j.val) (q : Fin n → ↥T)
    {B : Finset Site} (hq : ∀ u, N.footprint r ω (q u) ⊆ B)
    {E : ℝ} (hE : 0 ≤ E) (h : N.removalBudget W ν r ω k a S T e B E)
    (b : Fin n → Axis) :
    (∫ η, Trim.variation (N.layerRow W ν r ω k a S s η)
      (N.layerRow W ν r ω k a T t η) e ν q b ∂Height.law.toMeasure) ≤ E := by
  refine Trim.mean_matching ν e (N.profile_plan W ν r ω k a S s (N.depth k.1))
    (N.profile_plan W ν r ω k a T t (N.depth k.1)) q b ?_ (B := B) ?_ (k := N.k) (D := N.D) hE h
  · intro x
    funext σ j c
    simp only [Cluster.tuple,Posterior.record,profileRow,family,Function.comp_apply,he]
  · intro x σ τ hx
    exact funext fun u => N.record_support W ν r ω k a T t (q u) x (b u) (hq u) hx

theorem layer_variation (s : ↥(N.enlarged ω k)) (t : ↥(N.patch ω k))
    (q : Fin n → ↥(N.patch ω k))
    (hq : ∀ u, N.footprint r ω (q u) ⊆ N.zone r ω k false)
    {E : ℝ} (hE : 0 ≤ E) (h : N.farBudget W ν r ω k E)
    (b : Fin n → Axis) :
    (∫ η, Trim.variation (N.layerRow W ν r ω k (!k.1) (N.enlarged ω k) s η)
      (N.layerRow W ν r ω k (!k.1) (N.patch ω k) t η) (N.oldEntry ω k) ν q b
        ∂Height.law.toMeasure) ≤ E :=
  N.removal_variation W ν r ω k (!k.1) _ _ s t (N.oldEntry ω k) (fun _ => rfl) q hq hE h b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
