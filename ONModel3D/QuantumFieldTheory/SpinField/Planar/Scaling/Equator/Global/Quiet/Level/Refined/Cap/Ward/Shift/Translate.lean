module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Shift.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Exterior.Expand
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Source.Fixed
import Mathlib.Tactic.Ring

/-! In exterior word coordinates the reading at the enclosing disk is
an ordinary translation of the primary function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Shift

open Critical Filter
open QFTInfra.Foundation (Point Config radius)
open QFTInfra.CFT (inversion)
open Equator.Rigid (normalizedKernel)
open Equator.Rigid.Special
open Selection.Letter.Packet.Field
open Selection.Letter.Packet.Field.Plane
open Planar.Recovery.Plane.Footprint (planeLift)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Insertion.Radial (Good Word state vector vector_eq_state)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ D : ℝ} {n : ℕ} {w : Config 2 n} {r R : Spacing}
    (T : Component Q Δ) (l : Fin n → Fin 2) (z : ℂ)
local notation "K₁" => Stress.magneticExtension (normalizedKernel Q)
open Stress.Insertion.Radial.Compressed (inverseShift act)
open Ward.Exterior (image diagonal twice)
variable {y : ℂ}

private theorem cancel {a : ℝ} (ha : a ≠ 0) (b c d : ℝ) :
    a * -(b * (c/a*d)) = -b * (c*d) := by
  field_simp

theorem translated (hy : r.val + ‖y‖ ≤ R.val)
    (hw : Good (image w))
    (hx : Good (image (w - diagonal n (R.val⁻¹ • planeLift y)))) :
    Exterior.value (point T z r R y) l w =
      -((R.val^3)⁻¹) * Exterior.value T.vector l (w - diagonal n (R.val⁻¹ • planeLift y)) := by
  let a := hw.word l
  have ha : a.outer = w := twice w
  have hq : inverseShift a (R.val⁻¹ • planeLift y) =
      image (w - diagonal n (R.val⁻¹ • planeLift y)) := by
    funext k
    simp only [inverseShift,ha,image]
    rfl
  have hg : Good (inverseShift a (R.val⁻¹ • planeLift y)) := hq.symm ▸ hx
  let X : Radial.interior Q 0 r := ⟨central T r,central_inside T r⟩
  have hr := (le_add_of_nonneg_right (norm_nonneg _)).trans hy
  have hu : r.val + Critical.Interaction.radius (planeLift y) ≤ R.val := by
    have he : radius (planeLift y) = ‖y‖ :=
      (sq_eq_sq₀ (show 0 ≤ radius _ from Real.sqrt_nonneg _) (norm_nonneg _)).mp
        (Disk.plane_radius _)
    rw [Stress.Geometry.interaction_radius,he]
    exact hy
  have he := Interior.translate T.system R hr hu hg X
  change ⟪vector K₁ Δ a,Interior.read T.system R
    (Interior.shift T.system (planeLift y) (central T r))⟫ =
    ⟪act K₁ Δ a (1,R.val⁻¹ • planeLift y),Interior.read T.system R (central T r)⟫ at he
  rw [central_pair T hr] at he
  have hv : state K₁ Δ l (image w) = vector K₁ Δ a :=
    (vector_eq_state K₁ Δ a).symm
  have hn := (Stress.Insertion.Radial.size_pos Δ hw).ne'
  have hm : a.scale Δ = Stress.Insertion.Radial.size Δ (image w) := rfl
  rw [Exterior.value,Exterior.value,point_pair T z y hy,hv,he,act,Stress.Insertion.Radial.Compressed.weight]
  dsimp only
  rw [Stress.Insertion.Radial.energy_one,one_mul,one_smul,hq,hm,real_inner_smul_right]
  exact cancel hn _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Shift
end
