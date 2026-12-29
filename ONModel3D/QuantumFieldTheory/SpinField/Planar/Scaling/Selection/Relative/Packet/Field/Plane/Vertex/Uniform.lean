module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Support

/-! The Kelvin and similarity operations preserve the full Gram
matrix of tight words. Consequently the resulting large-distance
bound extends with the ambient second moment to every local reading. -/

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

open Stress.Shear.Net.Packet (linear linear_norm)
open Stress.Shear.Net.Window (invert_inner)

abbrev Window (r : Spacing) := {a : Block // Within (chamber 0 r) a}

def reading (r : Spacing) (w : Window r) := raw s.regular.products w.val

theorem reading_dense (r : Spacing) : Radial.interior Q 0 r =
    (Submodule.span ℝ (Set.range (reading s r))).topologicalClosure := by
  rw [Radial.interior,regionSpace_ball s.regular.products s.regular s.moments]
  have he : Set.range (reading s r) =
      {F | ∃ a : Block, Within (chamber 0 r) a ∧ F = raw s.regular.products a} := by
    ext F
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨w.val,w.property,rfl⟩
    rintro ⟨a,ha,rfl⟩
    exact ⟨⟨a,ha⟩,rfl⟩
  rw [he]
  rfl

def moved (hd : 2*r.val+2 < radius x) (w : Window r) :=
  raw s.regular.products (zoom Δ x (away hd) w.val)

theorem moved_gram (hd : 2*r.val+2 < radius x) (u v : Window r) :
    ⟪moved s hd u,moved s hd v⟫ = ⟪reading s r u,reading s r v⟫ := by
  have hw (w : Window r) : (center Δ unit x w.val).good :=
    center_good (w.property.mono (separate hd))
  have he (w : Window r) : reading s r w =
      place s x unit (raw s.regular.products (center Δ unit x w.val)) := by
    rw [place_raw,center,unplace]
    rfl
  rw [moved,moved,zoom,zoom,← place_raw s,← place_raw s,LinearIsometry.inner_map_map,
    he u,he v,LinearIsometry.inner_map_map]
  exact invert_inner _ s.normalized (hw u) (hw v)

def action (hd : 2*r.val+2 < radius x) :=
  linear (reading_dense s r) (moved s hd)

theorem action_norm (hd : 2*r.val+2 < radius x) (F : Radial.interior Q 0 r) :
    ‖action s hd F‖ ≤ ‖F‖ :=
  linear_norm (reading_dense s r) (g := reading s r) (fun _ _ => rfl) (moved_gram s hd) F

theorem action_eq (hd : 2*r.val+2 < radius x) (F : Radial.interior Q 0 r)
    (w : Window r) (he : F.val = reading s r w) :
    action s hd F = moved s hd w :=
  Stress.Shear.Net.Packet.single (reading_dense s r) (g := reading s r)
    (fun _ _ => rfl) (moved_gram s hd) F w he

theorem action_pair (hz : Eigen G Δ 3 z) (hp : Lowest z)
    (hd : 2*r.val+2 < radius x) (F : Radial.interior Q 0 r) :
    radius x ^ 6 * ⟪insertion s h z x unit,F.val⟫ =
      response s h z (double r) (action s hd F) := by
  let q := radius x ^ 6 • insertion s h z x unit
  let v := (double r).val ^ 3 • chart s h 0 (double r) z
  have he (w : Window r) : ⟪reading s r w,q⟫ = ⟪moved s hd w,v⟫ := by
    unfold q v
    rw [real_inner_smul_right,real_inner_smul_right,real_inner_comm (insertion ..),
      real_inner_comm (chart s h 0 (double r) z)]
    exact zoom_pair s h hz hp (away hd) (w.property.mono (separate hd)) (zoom_inside s hd w.property)
  have ht : ⟪F.val,q⟫ = ⟪action s hd F,v⟫ :=
    Stress.Shear.Net.Packet.test (reading_dense s r) (g := reading s r)
      (fun _ _ => rfl) (moved_gram s hd) F he
  unfold q v at ht
  rw [real_inner_smul_right,real_inner_smul_right,real_inner_comm (insertion ..),
    real_inner_comm (chart s h 0 (double r) z)] at ht
  exact ht

theorem uniform (hz : Eigen G Δ 3 z) (hp : Lowest z)
    (hd : 2*r.val+2 < radius x) {F : Radial.Ambient Q} (hF : F ∈ Radial.interior Q 0 r) :
    |radius x ^ 6 * ⟪insertion s h z x unit,F⟫| ≤ (2*r.val)^3 * ‖z‖ * ‖F‖ := by
  rw [action_pair s h hz hp hd ⟨_,hF⟩]
  apply (response_norm s h z (double r) _).trans
  exact mul_le_mul_of_nonneg_left (action_norm s hd _)
    (mul_nonneg (pow_nonneg (double r).property.le _) (norm_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
