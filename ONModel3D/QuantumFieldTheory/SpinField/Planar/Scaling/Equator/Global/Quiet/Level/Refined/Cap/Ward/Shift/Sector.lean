module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Shift.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Shift.Core
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mode.OffCentre

/-! Both point insertions and their weighted integral belong to the
same magnetic sector as the chosen primary. -/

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

open Conserved.Visibility (monochrome)
open NonGaussian (betaChi)
open Metric MeasureTheory

theorem point_transport {y : ℂ} (hy : r.val + ‖y‖ ≤ R.val) :
    point T z r R y = -((r.val^3)⁻¹ • transport T.system T.joint (planeLift y) r R T.vector) := by
  apply ext T.system
  intro n l x _ _
  rw [point_pair T z y hy,inner_neg_left,real_inner_comm]
  have he : Interior.shift T.system (planeLift y) (central T r) =
      (r.val^3)⁻¹ • Vertex.chart T.system T.joint (planeLift y) r T.vector := by
    rw [central,move,zero_add,Vertex.insertion]
  rw [he,map_smul]
  rfl

theorem point_mem (hT : T.vector ∈ monochrome Q Δ) {y : ℂ}
    (hy : r.val + ‖y‖ ≤ R.val) : point T z r R y ∈ monochrome Q Δ := by
  have hu : r.val + radius (planeLift y) ≤ R.val := by
    rw [← Stress.Geometry.interaction_radius,Mode.bound]
    exact hy
  rw [point_transport T z hy]
  exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (monochrome_map T.system T.joint hu hT))

theorem column_mem (hT : T.vector ∈ monochrome Q Δ)
    (hr : r.val + D ≤ R.val) : Port.column T z D r R ∈ monochrome Q Δ := by
  let U := monochrome Q Δ
  let _ : CompleteSpace U := (Conserved.Visibility.closed Q Δ).completeSpace_coe
  change Port.column T z D r R ∈ U
  rw [← U.orthogonal_orthogonal]
  intro v hv
  rw [real_inner_comm,column T z D r R v]
  refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
  have hh : r.val + ‖y‖ ≤ R.val := by
    rw [mem_ball,dist_zero_right] at hy
    exact (add_le_add_right hy.le _).trans hr
  rw [hv _ (point_mem T z hT hh),mul_zero]

variable {c : ℝ} {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

theorem column_core (a : Scalar.Law Q c Δ) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hT : T.vector ∈ Mode.core T.system c) (hr : r.val + D ≤ R.val) :
    Port.column T z D r R ∈ Mode.core T.system c := by
  rw [Conserved.Visibility.core T.system T.joint a hν hS hp hQ] at hT ⊢
  exact column_mem T z hT hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Shift
end
