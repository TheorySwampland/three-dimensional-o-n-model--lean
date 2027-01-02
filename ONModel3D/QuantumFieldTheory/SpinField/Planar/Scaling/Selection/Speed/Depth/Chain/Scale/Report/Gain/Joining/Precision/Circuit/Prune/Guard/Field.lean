module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Guard.Spot

/-! Joint bound on arbitrary rare field tests on the actual gap annuli. The enlarged shells may enclose one another. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Finset MeasureTheory
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Letter.Packet.Field.Annulus (band)
open Recovery.Strong.Magnetic (info info_le)
open Chain.Scale.Report.Gain.Joining
open Precision.Circuit.Prune
open Real (exp)
open scoped Classical

variable {t : ℝ}

def Guarded (μ : FieldLaw 2) (ht : 100 ≤ t) (η ρ D : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (x : I → Point 2) (r : I → Spacing) (X : I → Field 2 → ℝ),
    (Set.univ : Set I).PairwiseDisjoint (fun i => (gapRing (x i) (r i)).shell t) →
    (∀ i, Measurable[info (band (x i) (r i).val)] (X i)) →
    (∀ i ω, X i ω ∈ Set.Icc (0:ℝ) 1) →
    (∀ i, (∫ ω, X i ω ∂μ.toMeasure) ≤ η/2) →
      (∫ ω, ∏ i, X i ω ∂μ.toMeasure) ≤
        exp (D * bill (fun i => gapSpot ht (x i) (r i))) * ρ ^ Fintype.card I

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
