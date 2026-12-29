module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Join
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Initial.Skew

/-! The two supports need not share a prescribed annulus.
They suffice to separate every pair with one point on either side. -/
@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer

open scoped Topology

variable {s α : ℝ}

structure Zone where
  left : Set (Point 2)
  right : Set (Point 2)
  compact_left : IsCompact left
  compact_right : IsCompact right
  valid : ∀ p ∈ left ×ˢ right, Good (two p)

namespace Zone

variable (Z : Zone)

def site := Z.left ×ˢ Z.right

def square := Z.site ×ˢ Z.site

def clear := Z.square ∩ {u | Angular.Apart u}

theorem site_compact : IsCompact Z.site := Z.compact_left.prod Z.compact_right

theorem square_compact : IsCompact Z.square := Z.site_compact.prod Z.site_compact

theorem clear_measurable : MeasurableSet Z.clear :=
  Z.square_compact.measurableSet.inter open_apart.measurableSet

theorem separated {x y : Point 2} (hx : x ∈ Z.left) (hy : y ∈ Z.right) : x ≠ y :=
  Matrix.injective_pair_iff_ne.mp (Z.valid (x,y) ⟨hx,hy⟩).1

def ofWindow (W : Window s) : Zone :=
  ⟨W.left,W.right,W.compact_left,W.compact_right,fun _ hp => (W.pair hp).good⟩

def ofRegion {a : Sheet} (R : Initial.Region a) : Zone :=
  ⟨R.left,R.right,R.compact_left,R.compact_right,fun _ hp => Initial.head_good (R.pair hp)⟩

end Zone

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice
end
