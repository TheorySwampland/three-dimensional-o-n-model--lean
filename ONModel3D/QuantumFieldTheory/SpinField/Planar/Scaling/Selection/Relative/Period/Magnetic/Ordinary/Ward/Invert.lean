module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Ordinary.Ward.Scalar
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Transport

/-! Kelvin covariance of an individual scalar probe. Its exponent
is twice its own dimension, including in a mixed product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Ordinary.Ward

open Critical Reference Stress
open Letter.Packet.Field Letter.Packet.Field.Plane
open Letter.Packet.Field.Low (Setup)
open QFTInfra.Foundation (Point radius)
open QFTInfra.CFT (inversion)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Equator.Rigid (normalizedLaw normalizedKernel)
open Stress.Insertion.Radial (Lowest Eigen spatial)
open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Net.Window (raw)
open Annulus.Symmetry.Physical.Translation (shift)
open Current.Lattice.Unique (Within)
open Recovery.Layer.Match.Sphere (rev)
open Stress.Geometry (reflection_orthogonal radius_pos)
open Selection.Return.Local
open Vertex (zoom image spread)
open scoped RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r} {P : Smooth.Label s}
    (h : Vertex.Joint Q) {z : space Q Δ} {x : Point 2} {b R : Spacing} {a : Block}

local notation "u" => v.system
local notation "obs" => raw v.system.regular.products

private theorem zoom_at (hz : Scalar P z) (hx : x ≠ 0) (ha : Within (remote x b) a)
    (hR : obs (zoom Δ x hx a) ∈ Radial.interior Q 0 R) :
    response u h P.energy z R (obs (zoom Δ x hx a)) =
      radius x^(2*P.energy) * ⟪insertion u h P.energy z x b,obs a⟫ := by
  have hi := Vertex.image_inside u ha
  have he : obs (zoom Δ x hx a) =
      shift u x (Vertex.place u 0 (spread x hx) (obs (image Δ x a))) := by
    rw [← Vertex.place_shift,Vertex.place_raw]
    rfl
  rw [he] at hR
  rw [he,response_move u h hz.eigen hz.primary x (Vertex.scaled_chamber u _ _ hi) hR,
    response_scale,inversion_pair u h P.energy z ha]
  have hpow : (spread x hx).val^P.energy = radius x^(2*P.energy) := by
    rw [Real.rpow_mul (radius_pos hx).le,Real.rpow_ofNat]
    rfl
  rw [hpow]

theorem inversion_word (hz : Scalar P z) (hx : x ≠ 0) (hg : a.good)
    (ha : Within (remote x R) a)
    (hb : Within (remote (inversion x) b) (image Δ 0 a)) :
    ⟪insertion u h P.energy z (inversion x) b,obs (image Δ 0 a)⟫ =
      radius x^(2*P.energy) * ⟪insertion u h P.energy z x R,obs a⟫ := by
  have he := Vertex.double_image_at (Δ := Δ) hx hg ha hb
  have hw := Vertex.image_within (Δ := Δ) hb
  have hg' := Vertex.image_good_remote (Δ := Δ) hb
  have ht := Vertex.twist_window (reflection_orthogonal hx) hw hg'
  rw [he,Vertex.reflection_twice _ hx] at ht
  rw [inversion_pair u h P.energy z hb,he,same u h (d := P.energy)
    (Vertex.response_twist u h (reflection_orthogonal hx) (hz.mirror x hx) ht.1 ht.2)]
  exact zoom_at h hz hx ha (Vertex.word_inside u ht.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Ordinary.Ward
end
