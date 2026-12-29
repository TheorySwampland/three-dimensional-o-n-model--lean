module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Zoom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Compression.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Cross
import Mathlib.Tactic.Linarith

/-! Distant insertion points put the original test strictly
outside the unit aperture. The returned Kelvin windows stay
inside one fixed doubled ball independently of direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex

open Critical MeasureTheory Filter Stress
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open QFTInfra.Foundation (Point Config)
open Stress.Shear.Net.Window (Atom placed reflected radial)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ)

open QFTInfra.Foundation (radius)
open NonGaussian (betaChi)
open Recovery.Separation.Boundary (Markov)
open Recovery.Strong.Magnetic (info)
variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

open Stress.Insertion.Radial (Eigen Lowest UnitRadius flow flow_symm)
open Annulus.Symmetry.Physical.Translation (Represents dense shift test_pair)
local notation "G" => magneticExtension (normalizedKernel Q)
variable (h : Joint Q) {z : space Q Δ} {r R : Spacing}

open QFTInfra.CFT (inversion)
open Stress.Multiple.Expansion.Window (Block placeTest placeTest_image placeTest_apply kelvin kelvin_acts)
open Stress.Shear.Net.Window (raw unitTest unit_apply unit_support unplace Interior)
open Current.Lattice.Unique (Within)
open Recovery.Layer.Match.Sphere (rev)

open Stress.Multiple.Expansion.Window (placeTest_compact placeTest_support)
open Current.Lattice.Unique (radius_triangle regionSpace_ball)
variable {x : Point 2} {a : Block}

def double (r : Spacing) : Spacing := ⟨2*r.val,mul_pos two_pos r.property⟩

theorem away (hd : 2*r.val+2 < radius x) : x ≠ 0 := by
  rintro rfl
  have he : radius (0 : Point 2) = 0 := by simp [radius]
  linarith only [show 0 < r.val from r.property,hd,he]

theorem separate (hd : 2*r.val+2 < radius x) : chamber 0 r ⊆ remote x unit := by
  intro y hy
  have h₁ := radius_triangle x 0 y
  rw [sub_zero,sub_zero] at h₁
  change radius x ≤ radius (y-x) + radius y at h₁
  change radius (y-0) < r.val at hy
  rw [sub_zero] at hy
  change 1 < radius (y-x)
  linarith only [show 0 < r.val from r.property,hd,h₁,hy]

theorem image_footprint (ha : Within (remote x unit) a) (i : Fin a.n)
    {y : Point 2} (hy : y ∈ tsupport ⇑((image Δ x a).f i)) :
    ∃ u ∈ tsupport ⇑(a.f i), inversion (u-x) = y := by
  have hg := center_good (Δ := Δ) ha
  obtain ⟨v,hv,rfl⟩ := (kelvin_acts Δ).support (hg i) hy
  have he := unit_support Δ unit x (a.f i) hv
  change unit.val • v + x ∈ tsupport ⇑(a.f i) at he
  rw [unit,one_smul] at he
  exact ⟨v+x,he,by rw [add_sub_cancel_right]; rfl⟩

theorem zoom_support (hd : 2*r.val+2 < radius x) (ha : Within (chamber 0 r) a) :
    Within (chamber 0 (double r)) (zoom Δ x (away hd) a) := by
  have hy := ha.mono (separate hd)
  have hg := (center_good (Δ := Δ) hy).invert Δ
  intro i
  refine ⟨placeTest_compact _ _ _ (hg.compact i),?_⟩
  intro y h
  obtain ⟨v,hv,rfl⟩ := placeTest_support Δ (spread x (away hd)) x (hg.compact i) h
  obtain ⟨u,hu,rfl⟩ := image_footprint (Δ := Δ) hy i hv
  have hr := (ha i).2 hu
  change radius (u-0) < r.val at hr
  rw [sub_zero] at hr
  change radius (Compression.transform x u - 0) < 2 * r.val
  rw [sub_zero]
  exact (Compression.radius_bound (by linarith only [hr,hd])).trans_lt
    (mul_lt_mul_of_pos_left hr two_pos)

theorem zoom_inside (hd : 2*r.val+2 < radius x) (ha : Within (chamber 0 r) a) :
    raw s.regular.products (zoom Δ x (away hd) a) ∈ Radial.interior Q 0 (double r) := by
  rw [Radial.interior,regionSpace_ball s.regular.products s.regular s.moments]
  exact Current.Lattice.Unique.raw_mem _ (zoom_support hd ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
