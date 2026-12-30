module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Bin.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Compose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Scale

/-! An unnormalized insertion equals a column projection followed by
a gate. The squared cell norms govern both orders of multiplication
with the adjoint, hence both normalizations. -/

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

open Positive.Disk.Split (Multiple actual_ae trial)
open Positive.Disk.Gibbs.Bin (regularizer)
open ContinuousLinearMap (adjoint_inner_left)
variable [Fintype I] (hh : 1 ≤ h)

theorem compose (j : I) (x : State) :
    raw u b hh j x = b.gate j (actual hh u.project x) := by
  refine ext_inner_right ℝ fun y => (Positive.Disk.Split.dense_trials h).induction_on
    (p := fun y => ⟪raw u b hh j x,y⟫_ℝ = ⟪b.gate j (actual hh u.project x),y⟫_ℝ)
    y (isClosed_eq (by fun_prop) (by fun_prop)) fun G => ?_
  rw [Bin.gate_inner,← (rim S hh).inner_map_map,
    ← (rim S hh).inner_map_map (actual hh u.project x),L2.inner_def,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [raw_ae u b hh j x,actual_ae hh u.project x,b.fiber_gate j hh G]
    with p ha hb hc
  rw [ha,hb]
  change _ = ⟪⟪u.wave p.2,rim S hh x p⟫_ℝ • u.wave p.2,
    rim S hh (b.gate j (trial h G.val)) p⟫_ℝ
  rw [real_inner_smul_left,real_inner_smul_left]
  refine congrArg (_ * ·) ?_
  rw [L2.inner_def,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [piece_ae u b p.2 j,hc] with a hv hw
  rw [hv,hw]
  by_cases hm : a ∈ b.region p.2 j <;> simp [hm]

theorem compose_back (j : I) (x : State) :
    adjoint (raw u b hh j) x = actual hh u.project (b.gate j x) := by
  refine ext_inner_right ℝ fun y => ?_
  rw [adjoint_inner_left,compose,← Bin.gate_inner,Bin.project_inner]

theorem triple (j : I) (x : State) :
    Multiple S hh (raw u b hh j (adjoint (raw u b hh j) (raw u b hh j x)))
      (raw u b hh j x) (fun p => ‖piece u b p.2 j‖^2) := by
  filter_upwards [raw_ae u b hh j (adjoint (raw u b hh j) (raw u b hh j x)),
    raw_adjoint u b hh j (raw u b hh j x),raw_ae u b hh j x] with p he hf hg
  rw [he,hf,hg,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,u.unit,one_pow,mul_one,smul_smul,mul_comm]

theorem triple_back (j : I) (x : State) :
    Multiple S hh (adjoint (raw u b hh j) (raw u b hh j (adjoint (raw u b hh j) x)))
      (adjoint (raw u b hh j) x) (fun p => ‖piece u b p.2 j‖^2) := by
  filter_upwards [raw_adjoint u b hh j (raw u b hh j (adjoint (raw u b hh j) x)),
    raw_ae u b hh j (adjoint (raw u b hh j) x),raw_adjoint u b hh j x] with p he hf hg
  rw [he,hf,hg,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,u.unit,one_pow,mul_one,smul_smul,mul_comm]

variable {δ : ℝ} (hδ : 0 < δ)

theorem normalized (j : I) (x : State) :
    Multiple S hh (u.insert (cells u b hδ) hh j x)
      (raw u b hh j x) (fun p => regularizer δ (‖piece u b p.2 j‖^2)) := by
  filter_upwards [Positive.Disk.Split.actual_ae hh (u.place (cells u b hδ) j) x,
    raw_ae u b hh j x] with p he ht
  rw [Positive.Disk.Split.Column.insert,he,ht,regularizer,max_eq_left (sq_nonneg _)]
  exact smul_comm ⟪u.wave p.2,rim S hh x p⟫_ℝ
    (Real.sqrt (‖piece u b p.2 j‖^2 + δ))⁻¹ (piece u b p.2 j)

theorem normalized_back (j : I) (x : State) :
    Multiple S hh (adjoint (u.insert (cells u b hδ) hh j) x)
      (adjoint (raw u b hh j) x) (fun p => regularizer δ (‖piece u b p.2 j‖^2)) := by
  filter_upwards [u.adjoint_insert (cells u b hδ) hh j x,raw_adjoint u b hh j x]
    with p he ht
  rw [he,ht,regularizer,max_eq_left (sq_nonneg _)]
  change ⟪(Real.sqrt (‖piece u b p.2 j‖^2 + δ))⁻¹ • piece u b p.2 j,rim S hh x p⟫_ℝ •
    u.wave p.2 = _
  rw [real_inner_smul_left,smul_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Cut
end
