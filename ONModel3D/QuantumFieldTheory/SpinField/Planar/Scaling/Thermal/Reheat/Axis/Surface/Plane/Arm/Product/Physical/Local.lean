module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Share
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Hilbert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Separated
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Surface.Local

/-! Geometry of two separated holes and their control regions.
Both resets are localized at their own windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product

namespace Reset
export Planar.Recovery.Plane.Arm.Product.Reset (Ringed)
end Reset

namespace Physical

open Critical Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open Equator.Loop.Time
open Equator.Loop.Time.Light (Index)
open Equator.Plane.Bridge (Config)
open Equator.Contact.Outer (sites)
open Equator.Contact.Outer.Multiply
open Light.Plane (nested nested_le)
open Reset (Ringed reset reset_on)
open scoped Topology

/-- Two holes X and Y with rings Z and Z' inside separated windows X' and Y',
on which all conditional projections used below have magnetic limits. -/
structure Holes {Ξ : Type*} [MeasurableSpace Ξ] (ρ : Measure Ξ) (β : ℕ → Length.Band) (μ : FieldLaw 2)
    (π : ℕ → Ξ → Config) (G : Ξ → Field 2) (a : ℕ → Spacing) (X Y Z Z' X' Y' : Set ℂ) : Prop where
  first : Ringed X Y Z
  second : Ringed Y X Z'
  nonempty_first : X.Nonempty
  nonempty_second : Y.Nonempty
  measurable_first : MeasurableSet Z
  measurable_second : MeasurableSet Z'
  regular_first : Opening.Regular ρ β μ π G a X
  regular_second : Opening.Regular ρ β μ π G a Y
  regular_union : Opening.Regular ρ β μ π G a (X ∪ Y)
  regular_ring_first : Opening.Regular ρ β μ π G a Zᶜ
  regular_ring_second : Opening.Regular ρ β μ π G a Z'ᶜ
  open_first : IsOpen X'
  open_second : IsOpen Y'
  bounded_first : Bornology.IsBounded X'
  bounded_second : Bornology.IsBounded Y'
  inside_first : closure (X ∪ Z) ⊆ X'
  inside_second : closure (Y ∪ Z') ⊆ Y'
  windows : Disjoint (closure X') (closure Y')

variable (β : ℕ → Length.Band) {a : ℕ → Spacing}
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

include he in
theorem local_reset (hp : SeparatedProducts t (realize β (nested_le U hW) (ht.mono_left hu)))
    {X Y Z Z' X' Y' : Set ℂ} (hX : Disjoint X Z) (hY : Disjoint Y Z')
    (wX : Sweep.Window (X ∪ Z)) (wY : Sweep.Window (Y ∪ Z')) (oX : IsOpen X') (oY : IsOpen Y')
    (bX : Bornology.IsBounded X') (bY : Bornology.IsBounded Y') (iX : closure (X ∪ Z) ⊆ X')
    (iY : closure (Y ∪ Z') ⊆ Y') (hXY : Disjoint (closure X') (closure Y')) :
    Local (realize β (nested_le U hW) (ht.mono_left hu))
      (localNet β (nested_le U hW) (ht.mono_left hu) X')
      (Light.Ultra.operator (nested U W) (reset β a Y Z' hY))
      (Light.Ultra.operator (nested U W) (reset β a X Z hX)) := by
  have hat {A A' : Set ℂ} (hA : Sweep.Window A) (hAA : closure A ⊆ A') :
      Light.Plane.At (nested U W) t A' (Rows.patch (sites t alignedPose A)) :=
    ⟨closure A, hA.bounded.isCompact_closure, hAA, .of_forall fun p _ hp =>
      subset_closure ((Lower.Surface.fixed_test (t := t) hA p.1 p.2.1 _).mp hp)⟩
  exact hp oX oY bX bY hXY (hat wX iX) (hat wY iY) _ _
    (reset_on β a X Z hX (nested_le U hW) wX he) (reset_on β a Y Z' hY (nested_le U hW) wY he)

variable {β} {μ : FieldLaw 2}

theorem Holes.window_first {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {X Y Z Z' X' Y' : Set ℂ} (h : Holes ρ β μ π G a X Y Z Z' X' Y') : Sweep.Window (X ∪ Z) :=
  ⟨h.first.open_hole.measurableSet.union h.measurable_first, h.first.bounded_hole.union h.first.bounded_ring⟩

theorem Holes.window_second {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {X Y Z Z' X' Y' : Set ℂ} (h : Holes ρ β μ π G a X Y Z Z' X' Y') : Sweep.Window (Y ∪ Z') :=
  ⟨h.second.open_hole.measurableSet.union h.measurable_second, h.second.bounded_hole.union h.second.bounded_ring⟩

end Physical
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product
end
