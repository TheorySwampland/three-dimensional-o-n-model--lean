module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Act
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Share
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Region
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Physical.Generation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Surface.Local

/-! Two holes with separated control windows. The two controlled resets
belong to the algebras of these windows and their products compress. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Physical

open Critical Scaling Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Scaling.Equator.Loop.Time.Light (Index)
open Scaling.Equator.Plane.Bridge (Config)
open Scaling.Equator.Contact.Outer (sites)
open Scaling.Equator.Contact.Outer.Multiply
open Light.Plane (nested nested_le localNet)
open Reset (Ringed reset reset_on)
open scoped Topology

/-- Two holes X and Y with rings Z and Z' inside separated windows X' and Y',
on which all conditional projections used below have magnetic limits. -/
structure Holes {Ξ : Type*} [MeasurableSpace Ξ] (ρ : Measure Ξ) (ν : ProbabilityMeasure Config) (μ : FieldLaw 2)
    (π : ℕ → Ξ → Config) (G : Ξ → Field 2) (a : ℕ → Spacing) (X Y Z Z' X' Y' : Set ℂ) : Prop where
  first : Ringed X Y Z
  second : Ringed Y X Z'
  nonempty_first : X.Nonempty
  nonempty_second : Y.Nonempty
  measurable_first : MeasurableSet Z
  measurable_second : MeasurableSet Z'
  regular_first : Regular ρ ν μ π G a X
  regular_second : Regular ρ ν μ π G a Y
  regular_union : Regular ρ ν μ π G a (X ∪ Y)
  regular_ring_first : Regular ρ ν μ π G a Zᶜ
  regular_ring_second : Regular ρ ν μ π G a Z'ᶜ
  open_first : IsOpen X'
  open_second : IsOpen Y'
  bounded_first : Bornology.IsBounded X'
  bounded_second : Bornology.IsBounded Y'
  inside_first : closure (X ∪ Z) ⊆ X'
  inside_second : closure (Y ∪ Z') ⊆ Y'
  windows : Disjoint (closure X') (closure Y')

variable {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => Scaling.law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

include hS ha hl hn he in
theorem local_reset {X Y Z Z' X' Y' : Set ℂ} (hX : Disjoint X Z) (hY : Disjoint Y Z')
    (wX : Sweep.Window (X ∪ Z)) (wY : Sweep.Window (Y ∪ Z')) (oX : IsOpen X') (oY : IsOpen Y')
    (bX : Bornology.IsBounded X') (bY : Bornology.IsBounded Y') (iX : closure (X ∪ Z) ⊆ X')
    (iY : closure (Y ∪ Z') ⊆ Y') (hXY : Disjoint (closure X') (closure Y')) :
    Local (Light.Plane.realize hν (nested_le U hW) (ht.mono_left hu))
      (localNet hν (nested_le U hW) (ht.mono_left hu) X')
      (Light.Ultra.operator (nested U W) (reset a Y Z' hY))
      (Light.Ultra.operator (nested U W) (reset a X Z hX)) := by
  have hat {A A' : Set ℂ} (hA : Sweep.Window A) (hAA : closure A ⊆ A') :
      Light.Plane.At (nested U W) t A' (Rows.patch (sites t alignedPose A)) :=
    ⟨closure A, hA.bounded.isCompact_closure, hAA, .of_forall fun p _ hp =>
      subset_closure ((Lower.Surface.fixed_test (t := t) hA p.1 p.2.1 _).mp hp)⟩
  exact Physical.products hν hS ha hl hn hu hW ht he oX oY bX bY hXY (hat wX iX) (hat wY iY) _ _
    (reset_on a X Z hX (nested_le U hW) wX he) (reset_on a Y Z' hY (nested_le U hW) wY he)

theorem Holes.window_first {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {X Y Z Z' X' Y' : Set ℂ} (h : Holes ρ ν μ π G a X Y Z Z' X' Y') : Sweep.Window (X ∪ Z) :=
  ⟨h.first.open_hole.measurableSet.union h.measurable_first, h.first.bounded_hole.union h.first.bounded_ring⟩

theorem Holes.window_second {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {X Y Z Z' X' Y' : Set ℂ} (h : Holes ρ ν μ π G a X Y Z Z' X' Y') : Sweep.Window (Y ∪ Z') :=
  ⟨h.second.open_hole.measurableSet.union h.measurable_second, h.second.bounded_hole.union h.second.bounded_ring⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Physical
end
