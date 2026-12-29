module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Frame
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

/-! Split out any two different sites of a finite table. The
remaining coordinates retain their product measure, including
the empty table when there are exactly two sites. -/
@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response


open MeasureTheory Filter
open QFTInfra.Foundation
open scoped Topology


namespace Coordinates

variable {I : Type} [Fintype I] [DecidableEq I]

abbrev Rest (i : I) := {k : I // k ≠ i}

def separate (i : I) : (I → Point 2) ≃ᵐ Point 2 × (Rest i → Point 2) :=
  (Homeomorph.piSplitAt i (fun _ => Point 2)).toMeasurableEquiv

theorem separate_preserving (μ : Measure (Point 2)) [IsFiniteMeasure μ] (i : I) :
    MeasurePreserving (separate i) (Measure.pi fun _ : I => μ)
      (μ.prod (Measure.pi fun _ : Rest i => μ)) := by
  have hp := measurePreserving_piEquivPiSubtypeProd (fun _ : I => μ) (fun j => j = i)
  let _ : Fintype {j : I // j = i} := Subtype.fintype (fun j => j = i)
  have hq := measurePreserving_piUnique (fun _ : {j : I // j = i} => μ)
  exact (hq.prod (MeasurePreserving.id _)).comp hp

variable {i j : I}

abbrev Others (h : i ≠ j) := Rest (⟨j,h.symm⟩ : Rest i)

def partition (h : i ≠ j) :
    (I → Point 2) ≃ᵐ (Point 2 × Point 2) × (Others h → Point 2) :=
  ((separate i).trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _)
    (separate (⟨j,h.symm⟩ : Rest i)))).trans MeasurableEquiv.prodAssoc.symm

theorem split_pair (h : i ≠ j) (z : I → Point 2) :
    (partition h z).1 = (z i,z j) := by
  rfl

theorem split_same (h : i ≠ j) (x y : I → Point 2)
    (hs : ∀ k, k ≠ i → k ≠ j → x k = y k) :
    (partition h x).2 = (partition h y).2 := by
  funext k
  exact hs _ k.val.property (fun he => k.property (Subtype.ext he))

theorem split_preserving (μ : Measure (Point 2)) [IsFiniteMeasure μ] (h : i ≠ j) :
    MeasurePreserving (partition h) (Measure.pi fun _ : I => μ)
      ((μ.prod μ).prod (Measure.pi fun _ : Others h => μ)) := by
  have ht := separate_preserving μ (⟨j,h.symm⟩ : Rest i)
  exact ((measurePreserving_prodAssoc μ μ (Measure.pi fun _ : Others h => μ)).symm _).comp
    (((MeasurePreserving.id μ).prod ht).comp (separate_preserving μ i))

end Coordinates

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response
end
