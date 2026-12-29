module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Leg.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Unity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Scale

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin

open Critical Filter MeasureTheory Stress QFTInfra.Foundation
open Letter.Packet.Field
open Letter.Packet.Field.Plane.Vertex
open Letter.Packet.Field.Annulus.Symmetry.Physical.Translation (shift)
open Equator.Rigid (normalizedKernel)
open Stress.Insertion.Radial (flow)
open Thermal.Bond.Single (reciprocalScale)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Letter.Packet.Field.Radial.System Q Δ)
    {r R t : Spacing}
local notation "G" => magneticExtension (normalizedKernel Q)
open Letter.Packet.Field.Radial
open Stress.Fusion.Odd.Layer (normalized)
open Uniqueness.Rank.Radial.Wall.Read (space)
local notation "move" => Annulus.Symmetry.Physical.Translation.shift s

open Stress.Multiple.Expansion.Window (Block placeTest)
open Equator.Rigid (normalizedLaw)

def legMap (i : Fin 2) : RealTest →ₗ[ℝ] Ambient Q where
  toFun := leg s i
  map_add' a b := by
    apply Lp.ext
    filter_upwards [leg_ae s i (a+b),Lp.coeFn_add (leg s i a) (leg s i b),
      leg_ae s i a,leg_ae s i b] with ω h h' ha hb
    simp only [h,h',Pi.add_apply,ha,hb,componentTest,map_add]
  map_smul' c a := by
    apply Lp.ext
    filter_upwards [leg_ae s i (c • a),Lp.coeFn_smul c (leg s i a),
      leg_ae s i a] with ω h h' ha
    simp only [h,h',Pi.smul_apply,ha,componentTest,map_smul,RingHom.id_apply]

theorem place_leg (i : Fin 2) (ψ : RealTest) (x : Point 2) (a : Spacing) :
    place s x a (leg s i ψ) = leg s i (placeTest Δ a x ψ) :=
  place_raw s x a (⟨1,fun _ => i,fun _ => ψ⟩ : Block)

theorem place_moved (F : Ambient Q) (L N : ℕ) (j : Site) :
    place s 0 (Unity.mesh N) (movedAt s F L j) =
      place s (Unity.center L N j) (Unity.mesh N) F := by
  have he : movedAt s F L j = place s (node L j) unit F := by
    rw [place_shift,place_identity]
    rfl
  rw [he,scale_place,show Dilation.mesh (Unity.mesh N) unit = Unity.mesh N from
    Subtype.ext (mul_one (Unity.mesh N).val)]
  rfl

theorem mesh_power (N : ℕ) (Δ : ℝ) :
    side N^(Δ-3) = (Unity.mesh N).val^(3-Δ) := by
  change _ = (1 / side N)^(3-Δ)
  rw [one_div,Real.inv_rpow (side_pos N).le,← Real.rpow_neg (side_pos N).le,neg_sub]

def weights (f : RealTest) (L N : ℕ) (j : Site) := f (Unity.center L N j)

/-- After the physical dilation of the lattice sum its primary
field is exactly the smooth partition approximation. -/
theorem place_weighed (i : Fin 2) (f ψ : RealTest) (L N : ℕ) :
    place s 0 (Unity.mesh N) (weighed s (leg s i ψ) L (weights f L) N) =
      leg s i (Unity.approx Δ L N ψ f) := by
  change _ = legMap s i (Unity.approx Δ L N ψ f)
  rw [weighed,map_smul,map_sum,Finset.smul_sum,Unity.approx,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,place_moved,place_leg,map_smul,Unity.piece,map_smul,
    smul_comm (side N ^ (Δ-3)) (weights f L N j),mesh_power]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin
end
