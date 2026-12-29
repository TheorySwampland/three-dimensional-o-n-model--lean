module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Rotate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Motion

/-! Covariance under an orthogonal change of variables in a
punctured test. The radial packets allow overlapping windows. -/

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

theorem response_placed (z : space Q Δ) (a : Atom) (r : Spacing) :
    response s h z r (raw s.regular.products (a.val.place Δ r 0)) =
      r.val^3 * ⟪z,atom Q Δ a⟫ := by
  have he : raw s.regular.products (a.val.place Δ r 0) = (inside s r a).val := rfl
  rw [he,response_local,read_inside]

theorem twist_place_block (hB : B.transpose * B = 1) (Δ : ℝ) (r : Spacing) (a : Block) :
    (a.place Δ r 0).map (twist hB) = (a.map (twist hB)).place Δ r 0 := by
  have he : twist hB ∘ (placeTest Δ r 0 ∘ a.f) =
      placeTest Δ r 0 ∘ (twist hB ∘ a.f) := funext fun i => twist_place hB Δ r (a.f i)
  exact congrArg (fun f => Block.mk a.n a.l f) he

theorem response_twist (hB : B.transpose * B = 1)
    (hz : spatial G Δ B z = z) (ha : Within (chamber 0 r) a) (hg : a.good) :
    response s h z r (raw s.regular.products (a.map (twist hB))) =
      response s h z r (raw s.regular.products a) := by
  let b : Atom := ⟨a.map (unitTest Δ r 0),Shear.Net.Window.unit_interior Δ a
    (fun i => ⟨(hg i).1,(hg i).2,fun y hy => (ha i).2 hy⟩)⟩
  let c : Atom := ⟨b.val.map (twist hB),twist_interior hB b.property⟩

  have hb : b.val.place Δ r 0 = a := unplace Δ r 0 a
  have hc : c.val.place Δ r 0 = a.map (twist hB) :=
    (twist_place_block hB Δ r b.val).symm.trans (congrArg (fun d => d.map (twist hB)) hb)
  have he : spatial G Δ B (atom Q Δ b) = atom Q Δ c := packet_turn s hB b.property
  have ht := spatial_inner s.geometry.conformal hB z (atom Q Δ b)
  rw [hz,he] at ht
  rw [← hc,← hb,response_placed,response_placed,ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
