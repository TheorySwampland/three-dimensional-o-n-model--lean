module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry.Condition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Score.Digit

/-! The same finite label works at every sufficiently fine digit
resolution on the retained thermal layer. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar

open Filter Finset MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open Scaling.Equator Scaling.Equator.Loop.Time
open Scaling.Equator.Contact.Outer
open Equator.Plane.Bridge (Config)
open Equator.Plane (block layer)
open Equator.Contact.Outer.Entry.Reveal (seen)
open Recovery.Relay.Label (decode)
open StatisticalMechanics.PhaseDiagram
open scoped Classical

variable {A B : Finset Sweep.Site} {k : ℕ} {I : Type} [DecidableEq I]

export Recovery.Plane.Arm.Collar (indicator indicator_value)

variable {K : Type} [Fintype K] [DecidableEq K]
    {N : ℕ} {η : ℝ} {b : Config → K} {f : Equator.Contact.Outer.Entry.Head A B k → K → Fin (N+1)}

theorem fixed_digits (β : Length.Band) (hAB : A ⊆ B) (hη : 0 < η)
    (h : ∀ᶠ n : ℕ in atTop, Equator.Contact.Outer.Entry.Estimate (XY.freeState β) (seen B) (seen ↑(B \ A))
      (seen ↑(layer n \ B)) b η)
    (hs : (∑ j, ∫ x, |Recovery.Relay.Label.forecast (XY.freeState β).toMeasure (seen B) b j x -
      decode N (f (Equator.Contact.Outer.Entry.head A B k x) j)| ∂(XY.freeState β).toMeasure) ≤ η + η) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop, ∀ hkm : k ≤ m,
      Equator.Contact.Outer.Entry.left (XY.freeState β).toMeasure (Equator.Contact.Outer.Entry.head A B m)
        (Equator.Contact.Outer.Entry.observe (block m (layer n) \ block m B))
        (Label.tag (Multiply.Digit.lift hkm f)) ≤ 12 * η := by
  have hb := Finset.Subset.refl (∅ : Finset Sweep.Site)
  have hd : Disjoint B (∅ : Finset Sweep.Site) := Finset.disjoint_empty_right _
  filter_upwards [h] with n hn
  have hq := Finset.empty_subset (layer n)
  filter_upwards [Collar.Entry.fixed_conditioning (A := A) β hb hd hq hη] with m hfix
  intro hkm
  have hg := hn.digit (Equator.Contact.Outer.Entry.measurable_head A B m) (Equator.Contact.Outer.Entry.measurable_rest _ _ _ n m)
    (Equator.Contact.Outer.Entry.measurable_head_seen hAB m) (Equator.Contact.Outer.Entry.measurable_rest_seen m hq hd hb)
    (Multiply.Digit.lift hkm f) (Label.tag (Multiply.Digit.lift hkm f))
    (by simpa only [Multiply.Digit.lift_head] using hs) (hfix (Multiply.Digit.lift hkm f))
  rwa [Multiply.Clamp.left_exterior _ hb hd hq] at hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar
