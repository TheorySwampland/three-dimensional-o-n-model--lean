module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Endpoint.Far
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Endpoint.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Profile

/-! # A long edge in the physical layer

The posterior sees all the reports in the table. The coordinate singled
out by the geometry and the two spin windows are fixed before the
heights are sampled. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram

open Height.Distance (Budget Profile)
open Posterior NonGaussian

variable (N : Nets) (W : Grid.Window) (ν : Grid.Law) (r : ℕ)
    (ω : Sample) (k : Label) (a : Bool) (S : Finset Label)

def edgeBudget (A B : Finset Site) (E : ℝ) : Prop :=
  Budget N.k N.D (fun x => 2 * Height.Endpoint.spinInformation ν
    ((N.family W ν r ω k a S).signal_measurable x) A B) E

theorem edgeBudget_symm (A B : Finset Site) {E : ℝ}
    (h : N.edgeBudget W ν r ω k a S A B E) : N.edgeBudget W ν r ω k a S B A E :=
  Height.Distance.Budget.mono h fun x => by
    rw [Height.Endpoint.spinInformation_symm ν _ A B]

theorem record_support (s j : ↥S) (x : Profile) (b : Axis) {A : Finset Site}
    (h : N.footprint r ω j ⊆ A) :
    let T := N.profileRow W ν r ω k a S s x
    DependsOn (Posterior.record T.signal T.velocity j b) (A : Set Site) := by
  have hh := N.family_support W ν r ω k a S j x
  intro T
  exact Height.Endpoint.record_depends
    (fun c _ _ he => hh.1 c fun u hu => he u (h hu))
    (fun c _ _ he => hh.2 b c fun u hu => he u (h hu))

theorem layer_distance (s : ↥S) {n : ℕ} (q : Fin n → ↥S) (l : Fin n)
    {A B : Finset Site} (ha : N.footprint r ω (q l) ⊆ A)
    (hb : ∀ t, t ≠ l → N.footprint r ω (q t) ⊆ B)
    {E : ℝ} (hE : 0 ≤ E) (h : N.edgeBudget W ν r ω k a S A B E)
    (b : Fin n → Axis) :
    (∫ η, Trim.distance (N.layerRow W ν r ω k a S s η) ν q b l ∂Height.law.toMeasure) ≤ E :=
  Trim.mean_distance ν (N.profile_plan W ν r ω k a S s (N.depth k.1)) q b l
    (A := A) (B := B) (fun x => N.record_support W ν r ω k a S s _ x _ ha)
    (fun x t ht => N.record_support W ν r ω k a S s _ x _ (hb t ht))
    (m := N.k) (D := N.D) hE h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
