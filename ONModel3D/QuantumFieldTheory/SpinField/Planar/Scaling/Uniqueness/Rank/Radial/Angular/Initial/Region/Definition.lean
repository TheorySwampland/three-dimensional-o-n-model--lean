module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Move

/-! Compact dipole windows adapted to an incoming sheet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Initial

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

structure Region (a : Sheet) where
  left : Set (Point 2)
  right : Set (Point 2)
  compact_left : IsCompact left
  compact_right : IsCompact right
  valid : ∀ x ∈ left, ∀ y ∈ right, Good (Fin.append ![x,y] a.z)

namespace Region

variable {a : Sheet} (R : Region a)

def site := R.left ×ˢ R.right

def square := R.site ×ˢ R.site

def clear := R.square ∩ {u | Apart u}

theorem site_compact : IsCompact R.site := R.compact_left.prod R.compact_right

theorem square_compact : IsCompact R.square := R.site_compact.prod R.site_compact

theorem clear_measurable : MeasurableSet R.clear :=
  R.square_compact.measurableSet.inter open_apart.measurableSet

theorem pair {p : Location} (h : p ∈ R.site) : Good (Fin.append (two p) a.z) :=
  R.valid _ h.1 _ h.2

theorem separated {x y : Point 2} (hx : x ∈ R.left) (hy : y ∈ R.right) : x ≠ y :=
  Matrix.injective_pair_iff_ne.mp (Fin.append_injective_iff.mp (R.valid x hx y hy).1).1

end Region

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Initial
end
