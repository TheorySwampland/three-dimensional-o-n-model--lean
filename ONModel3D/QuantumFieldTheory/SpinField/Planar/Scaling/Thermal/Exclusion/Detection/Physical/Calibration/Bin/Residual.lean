module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Bin.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Bin.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.GateMap

/-! The loss of one normalized cell is bounded by the square root
of the regularization parameter times the input norm. No minimum
probability for individual cells is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Cut

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open scoped Classical InnerProductSpace Topology
open Thermal.Exclusion.Detection.Positive (prior)
open Positive.Disk.Gibbs (Bin)
open Positive.Disk.Split (Mask Rim Core Outer Space Column Cells Nonnegative actual rim)
open Positive.Cross.Plane (State)
open ContinuousLinearMap (adjoint)
variable {h : ℕ} {S : Mask h} {I : Type} (u : Column S) (b : Bin S I)

open Positive.Disk.Split (actual_ae norm_actual)
open Positive.Disk (origin)
open Positive.Disk.Gibbs (regularized)

variable [Fintype I] (hh : 1 ≤ h) {δ : ℝ} (hδ : 0 < δ)

theorem cell_error (k : I) (x : State) :
    dist (actual hh (cells u b hδ).projection (raw u b hh k x)) (raw u b hh k x) ≤
      Real.sqrt δ * ‖x‖ := by
  let P := (cells u b hδ).projection
  let v := raw u b hh k x
  rw [← (rim S hh).dist_map,← (rim S hh).norm_map x,dist_eq_norm]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (rim S hh (actual hh P v)) (rim S hh v),actual_ae hh P v,
    raw_ae u b hh k x] with p hs ht he
  change ‖(rim S hh (actual hh P v) - rim S hh v) p‖ ≤ _
  rw [hs,Pi.sub_apply,ht]
  change ‖P.op p.2 (rim S hh v p) - rim S hh v p‖ ≤ _
  unfold v
  rw [he,map_smul,← smul_sub,norm_smul,← dist_eq_norm,mul_comm (Real.sqrt δ)]
  have ha := norm_inner_le_norm (𝕜 := ℝ) (u.wave p.2) (rim S hh x p)
  rw [u.unit,one_mul] at ha
  exact mul_le_mul ha (regularized (piece u b p.2) (orthogonal u b p.2) hδ k)
    dist_nonneg (norm_nonneg _)

theorem residual {ε L : ℝ} {v : I → State} (hv : ∑ k, ‖v k‖ ≤ L)
    (he : dist origin (∑ k, b.operator k (actual hh u.project (v k))) ≤ ε) :
    dist (actual hh (cells u b hδ).projection origin) origin ≤ 2 * ε + Real.sqrt δ * L := by
  refine vacuum_error (w := fun k => raw u b hh k (v k))
    (norm_actual hh _) (fun k => cell_error u b hh hδ k (v k)) hv ?_
  simpa only [compose,Bin.operator_apply] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Cut
end
