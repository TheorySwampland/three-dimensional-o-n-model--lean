module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Compose

/-! Angular cell gates are contractions on the observed plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs.Bin

open Split (Mask Core Rim Base Outer rim separate trial readings radial density)
open Cross.Plane (State value agrees)

variable {S : Mask h} {J : Type} (b : Bin S J) (j : J)

def linear : State →ₗ[ℝ] State where
  toFun := b.gate j
  map_add' x y := by
    refine ext_inner_right ℝ fun z => ?_
    rw [gate_inner,inner_add_left,inner_add_left,gate_inner,gate_inner]
  map_smul' c x := by
    refine ext_inner_right ℝ fun z => ?_
    rw [gate_inner,real_inner_smul_left,real_inner_smul_left,gate_inner]
    rfl

theorem gate_bound (x : State) : ‖b.gate j x‖ ≤ ‖x‖ := by
  rw [← Cross.Plane.embed.norm_map,← Cross.Plane.embed.norm_map x]
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [Disk.Cone.part_ae (b.event_measurable j) (Cross.Plane.embed x)] with σ he
  change ‖Disk.Cone.part (b.event_measurable j) (Cross.Plane.embed x) σ‖ ≤ _
  rw [he]
  by_cases hm : σ ∈ b.event j <;> simp [hm]

def operator : State →L[ℝ] State :=
  (b.linear j).mkContinuous 1 (fun x => (b.gate_bound j x).trans_eq (one_mul _).symm)

theorem operator_norm : ‖b.operator j‖ ≤ 1 :=
  (b.operator j).opNorm_le_bound zero_le_one fun x =>
    (b.gate_bound j x).trans_eq (one_mul _).symm

theorem operator_apply (x : State) : b.operator j x = b.gate j x := rfl

end Gibbs.Bin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
