module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Digit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Ramp
import Mathlib.Tactic.Linarith

/-! A label on the inner digits and retained rim gives one planar
indicator per symbol. Its redraw error is controlled at every sufficiently
fine larger depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar

open Filter Finset MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open Scaling.Equator Scaling.Equator.Loop.Time
open Scaling.Equator.Contact.Outer
open Plane.Bridge (Config)
open Plane (block layer)
open Entry.Reveal (seen)
open Recovery.Relay.Label (decode)
open NonGaussian (betaChi)
open scoped Classical

variable {A B : Finset Sweep.Site} {k : ℕ} {I : Type} [DecidableEq I]

def indicator (hAB : A ⊆ B) (f : Entry.Head A B k → I) (j : I) : Hole.Reading where
  s := block k B
  f := fun w => Redraw.flag j
    (f (Light.Wave.restrictBits (Plane.block_mono le_rfl hAB) w,
      Light.Wave.restrictBits Finset.sdiff_subset w))
  le_one w := by
    unfold Redraw.flag
    split <;> norm_num

theorem indicator_value (hAB : A ⊆ B) (f : Entry.Head A B k → I) (j : I) (σ : Config) :
    (indicator hAB f j).value σ = Redraw.flag j (f (Entry.head A B k σ)) :=
  rfl

variable {ν : ProbabilityMeasure Config} {K : Type} [Fintype K] [DecidableEq K]
    {N : ℕ} {η : ℝ} {b : Config → K} {f : Entry.Head A B k → K → Fin (N+1)}

theorem fixed_digits (hν : IsFreeBoundaryState betaChi ν) (hAB : A ⊆ B) (hη : 0 < η)
    (h : ∀ᶠ n : ℕ in atTop, Entry.Estimate ν (seen B) (seen ↑(B \ A))
      (seen ↑(layer n \ B)) b η)
    (hs : (∑ j, ∫ x, |Recovery.Relay.Label.forecast ν.toMeasure (seen B) b j x -
      decode N (f (Entry.head A B k x) j)| ∂ν.toMeasure) ≤ η + η) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop, ∀ hkm : k ≤ m,
      Entry.left ν.toMeasure (Entry.head A B m)
        (Entry.observe (block m (layer n) \ block m B))
        (Label.tag (Multiply.Digit.lift hkm f)) ≤ 12 * η := by
  have hb := Finset.Subset.refl (∅ : Finset Sweep.Site)
  have hd : Disjoint B (∅ : Finset Sweep.Site) := Finset.disjoint_empty_right _
  filter_upwards [h] with n hn
  have hq := Finset.empty_subset (layer n)
  filter_upwards [Entry.fixed_conditioning (A := A) hν hb hd hq hη] with m hfix
  intro hkm
  have hg := hn.digit (Entry.measurable_head A B m) (Entry.measurable_rest _ _ _ n m)
    (Entry.measurable_head_seen hAB m) (Entry.measurable_rest_seen m hq hd hb)
    (Multiply.Digit.lift hkm f) (Label.tag (Multiply.Digit.lift hkm f))
    (by simpa only [Multiply.Digit.lift_head] using hs) (hfix (Multiply.Digit.lift hkm f))
  rwa [Multiply.Clamp.left_exterior _ hb hd hq] at hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar
end
