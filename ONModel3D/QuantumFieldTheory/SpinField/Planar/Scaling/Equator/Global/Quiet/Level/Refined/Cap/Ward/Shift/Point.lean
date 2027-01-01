module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Column.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Move
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Source.Fixed
import Mathlib.Tactic.FinCases

/-! Read a single point insertion in the enclosing disk. The
translation acts on the interior vector at its actual physical scale. -/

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

def central (r : Spacing) :=
  Vertex.insertion T.system T.joint T.vector 0 r

theorem central_inside (r : Spacing) : central T r ∈ Radial.interior Q 0 r :=
  Vertex.insertion_inside T.system T.joint T.vector 0 r

theorem central_pair (hr : r.val ≤ R.val) (v : space Q Δ) :
    ⟪v,Interior.read T.system R (central T r)⟫ =
      (R.val^3)⁻¹ * ⟪T.vector,v⟫ := by
  let X : Radial.interior Q 0 R := ⟨central T r,Stress.Shear.Net.Law.localSpace_mono
    _ _ hr (central_inside T r)⟩
  change ⟪v,Interior.read T.system R X.val⟫ = _
  rw [real_inner_comm,Interior.read_ball,← Vertex.chart_inner T.system 0 R T.joint]
  change ⟪Vertex.insertion T.system T.joint T.vector 0 r,_⟫ = _
  rw [Vertex.insertion_pair T.system T.joint T.eigen hr
      (Vertex.chart_outside T.system 0 R T.joint v),
    Vertex.insertion,real_inner_smul_left,LinearIsometry.inner_map_map]

def point (r R : Spacing) (y : ℂ) :=
  (Vertex.chart T.system T.joint (planeLift z) R).toContinuousLinearMap.adjoint
    (T.insertion r (y+z))

theorem move (u v : Point 2) (r : Spacing) :
    Interior.shift T.system u (Vertex.insertion T.system T.joint T.vector v r) =
      Vertex.insertion T.system T.joint T.vector (v+u) r :=
  Vertex.shift_insertion T.system T.joint T.vector u v r

theorem point_pair (y : ℂ) (hy : r.val + ‖y‖ ≤ R.val) (v : space Q Δ) :
    ⟪point T z r R y,v⟫ =
      -⟪v,Interior.read T.system R (Interior.shift T.system (planeLift y) (central T r))⟫ := by
  have hx : r.val + Critical.Interaction.radius (planeLift y) ≤ R.val := by
    have he : radius (planeLift y) = ‖y‖ :=
      (sq_eq_sq₀ (show 0 ≤ radius _ from Real.sqrt_nonneg _) (norm_nonneg _)).mp
        (Disk.plane_radius _)
    rw [Stress.Geometry.interaction_radius,he]
    exact hy
  let X : Radial.interior Q 0 R := ⟨_,Interior.shift_ball T.system hx (central_inside T r)⟩
  have hm := (Interior.shift T.system (planeLift z)).inner_map_map
    X.val (Vertex.chart T.system T.joint 0 R v)
  have hc : Interior.shift T.system (planeLift z) (Vertex.chart T.system T.joint 0 R v) =
      Vertex.chart T.system T.joint (planeLift z) R v := Column.shifted _ _ _ _ _
  have he : planeLift (y+z) = planeLift y + planeLift z := by
    funext i
    fin_cases i <;> simp [planeLift]
  have hX : X.val = Vertex.insertion T.system T.joint T.vector (planeLift y) r := by
    change Interior.shift T.system (planeLift y) (central T r) = _
    rw [central,move,zero_add]
  rw [hc,hX,move,← he] at hm
  rw [point,ContinuousLinearMap.adjoint_inner_left,Component.insertion,inner_neg_left]
  apply congrArg Neg.neg
  refine hm.trans ?_
  rw [← hX,Vertex.chart_inner,real_inner_comm]
  exact congrArg (inner ℝ v) (Interior.read_ball T.system R X).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Shift
end
