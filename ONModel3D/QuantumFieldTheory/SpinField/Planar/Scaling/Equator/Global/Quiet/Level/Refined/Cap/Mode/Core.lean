module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mode.Heat

/-! The closed real span of the single positive magnetic insertions reduces radial heat. Its vectors are determined by the exterior readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Mode

open Critical Critical.Interaction Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space future)
open Planar.Recovery.Plane.Footprint (planeLift)
open Scalar (Test)
open Pose (near)
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {c Δ T R r t : ℝ} {w : ℂ} {a : Test Q c} {d : Scalar.Law Q c Δ}
open NonGaussian (betaChi)
open Selection.Letter.Packet.Field
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Channel (output record)
open Cayley (Far)
open Stress.Insertion.Radial (flow flow_symm UnitRadius)
open Plane.Vertex (Joint chart chart_outer chart_inside chart_inward)
variable (s : Radial.System Q Δ) (h : Joint Q)
local notation "E" => Uniqueness.Rank.Radial.Wall.Read.space Q Δ
local notation "fₜ" => flow (Stress.magneticExtension (Rigid.normalizedKernel Q)) Δ

def samples (s : Radial.System Q Δ) (c : ℝ) :
    {a : Test Q c // Far a} → E := fun a => output s false a.property

def core (s : Radial.System Q Δ) (c : ℝ) : Submodule ℝ E :=
  (Submodule.span ℝ (Set.range (samples s c))).topologicalClosure

theorem closed (c : ℝ) : IsClosed (core s c : Set E) := isClosed_closure

theorem single (ha : Far a) : output s false ha ∈ core s c :=
  Submodule.le_topologicalClosure _
    (Submodule.subset_span (show output s false ha ∈ Set.range (samples s c) from ⟨⟨a,ha⟩,rfl⟩))

theorem read {u v : E} (h₁ : u ∈ core s c) (h₂ : v ∈ core s c)
    (he : ∀ (a : Test Q c) (ha : Far a), ⟪u,output s false ha⟫_ℝ =
      ⟪v,output s false ha⟫_ℝ) : u = v := by
  let V := innerSL ℝ (u-v)
  have hk : core s c ≤ V.ker := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) V.isClosed_ker
    rintro _ ⟨⟨a,ha⟩,rfl⟩
    change ⟪u-v,output s false ha⟫_ℝ = 0
    rw [inner_sub_left,he,sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp
    (show ⟪u-v,u-v⟫_ℝ = 0 from hk ((core s c).sub_mem h₁ h₂)))

theorem project (c : ℝ) (v : E) : ∃ u ∈ core s c,
    ∀ (a : Test Q c) (ha : Far a), ⟪v,output s false ha⟫_ℝ = ⟪u,output s false ha⟫_ℝ := by
  let : CompleteSpace (core s c) := (closed s c).completeSpace_coe
  refine ⟨_,(core s c).starProjection_apply_mem v,fun a ha => ?_⟩
  have he : ⟪output s false ha,v-(core s c).starProjection v⟫_ℝ = 0 :=
    (core s c).sub_starProjection_mem_orthogonal v _ (single s ha)
  rw [real_inner_comm,inner_sub_left] at he
  exact sub_eq_zero.mp he

include h in
theorem stable (d : Scalar.Law Q c Δ) (ht : t ∈ Ioc (0:ℝ) 1)
    {u : E} (hu : u ∈ core s c) : fₜ t u ∈ core s c := by
  let U := (core s c).comap (fₜ t).toLinearMap
  have hc : IsClosed (U : Set E) := (closed s c).preimage (fₜ t).continuous
  suffices hU : core s c ≤ U from hU hu
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hc
  rintro _ ⟨⟨a,ha⟩,rfl⟩
  change fₜ t (output s false ha) ∈ core s c
  rw [← farther s h d false ha ht]
  exact single s _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Mode
end
