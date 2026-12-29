module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Angle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Envelope
import Mathlib.Tactic.Linarith

/-! The Kelvin images of a fixed word converge in the actual
field norm. The limit is the ordinary orthogonal reflection in
the hyperplane perpendicular to the asymptotic direction. -/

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
open Current.Lattice.Unique (regionSpace_ball)
variable {x : Point 2} {a : Block}

open Equator.Rigid.Special.Interior (twist twist_apply twist_support twist_interior twist_place packet_turn)
open Stress.Insertion.Radial (spatial spatial_inner)
variable {B : Tensor}

open ConstructiveQFT.Model.Ising3D.ScalingLimit (rotationPointEquiv)

theorem twist_compact (hB : B.transpose * B = 1) (ha : a.compact) :
    (a.map (twist hB)).compact := fun i =>
  (ha i).comp_homeomorph
    (rotationPointEquiv B.transpose (Shear.Net.Law.transpose_orthogonal B hB)).toHomeomorph

theorem large {x : Point 2} (hs : 4*r.val+2 < radius x) :
    2*r.val+2 < radius x := by linarith only [hs,show 0 < r.val from r.property]

theorem direction_ne {u : Point 2} (hu : radius u = 1) : u ≠ 0 := by
  rintro rfl
  norm_num [radius] at hu

theorem word_limit {x : ℕ → Point 2} {u : Point 2}
    (hd : Tendsto (fun n => radius (x n)) atTop atTop)
    (hu : Tendsto (fun n => (radius (x n))⁻¹ • x n) atTop (𝓝 u))
    (hn : radius u = 1) (hs : ∀ n, 4*r.val+2 < radius (x n))
    (ha : Within (chamber 0 r) a) :
    Tendsto (fun n => raw s.regular.products (zoom Δ (x n) (away (large (hs n))) a))
      atTop (𝓝 (raw s.regular.products
        (a.map (twist (Geometry.reflection_orthogonal (direction_ne hn)))))) := by
  let hB := Geometry.reflection_orthogonal (direction_ne hn)
  let f := fun n => (zoom Δ (x n) (away (large (hs n))) a).f
  let g := (a.map (twist hB)).f
  suffices h : Converges f g from table s a.l h
  refine ⟨twist_compact hB (fun i => (ha i).1),fun j i =>
    (zoom_support (Δ := Δ) (large (hs j)) ha i).1,?_,?_⟩
  · intro i y
    change Tendsto _ _ (𝓝 (twist hB (a.f i) y))
    rw [twist_apply,Geometry.reflection_symm]
    exact entry_limit Δ hd hu hn (fun j => large (hs j)) ha i y
  choose b hb hh using entry_bound Δ ha
  exact ⟨b,hb,fun j i => hh i (x j) (hs j) _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
