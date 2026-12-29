module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Ground.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel.Ground

/-! The endpoint projection of the centered trace stays in the
closed span of neutral contractions and reads the trace positively. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Ground

open Critical Critical.Interaction Filter MeasureTheory Stress
open QFTInfra.Foundation QFTInfra.CFT
open Crossing (Spectrum)
open scoped Topology InnerProductSpace

open Stress.Insertion Stress.Insertion.Radial
open Stress.Geometry
open Dose.Leg (Geometry Magnetic)
open Dose.Neutral.Dipole
open Uniqueness.Rank.Radial hiding step
open Dose.Leg.Insert (contracted)

variable {K : Kernel 2} {Δ e : ℝ}

variable (h : Geometry K Δ)

theorem neutral (e : ℝ) : Channel.ground h e ∈ Dose.Leg.Insert.neutral K Δ := by
  rw [Channel.ground]
  refine (Dose.Leg.Insert.neutral K Δ).smul_mem _ ?_
  refine Energy.cut_invariant h.conformal h.bounded e (Submodule.isClosed_topologicalClosure _)
    (flow_mem h) ?_
  rw [shot,pairAt]
  exact (Dose.Leg.Insert.neutral K Δ).sub_mem
    (trace_mem K Δ (antipodal axis_unit (by norm_num) (by norm_num))) (vacuum_mem K Δ)

theorem pos (hn : Channel.ground h e ≠ 0) :
    0 < ⟪Channel.ground h e,base K Δ⟫_ℝ := by
  let y := shot K Δ (1/2) unitAxis
  let z := Energy.cut h.conformal h.bounded e y
  have hz : z ≠ 0 := by
    intro he
    apply hn
    change ((1/2:ℝ)^e)⁻¹ • z = 0
    rw [he,smul_zero]
  have hh : ⟪z,y-z⟫_ℝ = 0 := Energy.cut_perp h.conformal h.bounded e y z
    (Energy.cut_mem h.conformal h.bounded e y)
  rw [inner_sub_right,sub_eq_zero] at hh
  rw [base,← shot_axis,Channel.ground,real_inner_smul_left]
  exact mul_pos (inv_pos.mpr (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<1/2) _))
    (hh.trans_gt (real_inner_self_pos.mpr hz))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Ground
end
