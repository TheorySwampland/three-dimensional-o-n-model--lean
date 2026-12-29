module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet.Cubic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Support
import Mathlib.Tactic.Ring

/-! The Gaussian report table gives a single specified spatial wall
component at all late radii. When this component tends to zero the
trace ray may be chosen with physical length tending to infinity. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet

open Critical Collision Filter NonGaussian
open Trace (mesh)
open Stress.Fixed (prediction prediction_nonneg)
open Stress.Fixed.Construction.Mesh (Parameters)
open Peak.Wall (trajectory_local)
open Selection.Observation.Estimate.Discrete (signal)
open Selection.Observation.Estimate.Discrete.Change.Coarse (trajectory)
open scoped Topology

theorem long_length {b : ℕ → ℝ} (hb : ∀ j, 0 ≤ b j) (ht : Tendsto b atTop (𝓝 0)) :
    ∃ R : ℕ → ℕ, Tendsto (fun j => (mesh j).val * R j) atTop atTop ∧
      Tendsto (fun j => (mesh j).val * R j * b j) atTop (𝓝 0) := by
  let c (j : ℕ) := b j + (mesh j).val
  have hc (j) : 0 < c j := add_pos_of_nonneg_of_pos (hb j) (mesh j).property
  have hl : Tendsto c atTop (𝓝 0) := by
    simpa only [add_zero] using ht.add Trace.vanishing
  have hs : Tendsto (fun j => Real.sqrt (c j)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using hl.sqrt
  let q (j : ℕ) := ⌊(Real.sqrt (c j))⁻¹⌋₊
  have hq : Tendsto q atTop atTop := tendsto_nat_floor_atTop.comp
    (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hs,.of_forall fun j => Real.sqrt_pos.mpr (hc j)⟩))
  let R (j : ℕ) := (j+1) * q j
  have hr (j) : (mesh j).val * R j = (q j : ℝ) := by
    change ((↑(j+1:ℕ):ℝ))⁻¹ * (↑((j+1)*q j):ℝ) = _
    rw [Nat.cast_mul,inv_mul_cancel_left₀ (by positivity)]
  refine ⟨R,?_,?_⟩
  · simp only [hr]
    exact tendsto_natCast_atTop_atTop.comp hq
  simp only [hr]
  refine squeeze_zero (fun j => mul_nonneg (Nat.cast_nonneg _) (hb _)) (fun j => ?_) hs
  have hp := Real.sqrt_pos.mpr (hc j)
  refine (mul_le_mul (Nat.floor_le (inv_pos.mpr hp).le)
    (show b j ≤ c j from le_add_of_nonneg_right (mesh j).property.le) (hb j)
    (inv_pos.mpr hp).le).trans_eq ?_
  rw [inv_mul_eq_div,div_eq_iff hp.ne',← sq,Real.sq_sqrt (hc j).le]

variable {ν : State} {α κ A : ℝ} {k : ℕ} (hν : IsFreeBoundaryState betaChi ν)
    (hk : 4 ≤ (k:ℝ)) (D : ℝ) (hp : Parameters α κ) (hA : 0 ≤ A)

include hν hp hA

theorem actual_signal :
    let V := trajectory ν k hk D α κ A
    ∀ᶠ j in atTop, signal V (stamp j) = 3 * prediction (component V j) (j+1) := by
  intro V
  filter_upwards [stamp_limit.eventually (trajectory_local hν hk D hp hA)] with j hj
  obtain ⟨_,_,hu,_⟩ := hj
  rw [total _ hu.cubic 1,stamp_terminal,component,stamp,Selection.Speed.spacing_neg_log]

theorem actual_rays :
    let V := trajectory ν k hk D α κ A
    Tendsto (fun j => prediction (component V j) (j+1)) atTop (𝓝 0) →
    ∃ (R : ℕ → ℕ) (M : ℕ → Trace.Mirror ν),
      Tendsto (fun j => (mesh j).val * R j) atTop atTop ∧
      (∀ᶠ j in atTop, (M j).axis = Trace.Sparse.axis ∧ (M j).level = 0 ∧
        (M j).trace.value = forceRay (j+1) (R j) (mesh j) (component V j)) ∧
      Tendsto (fun j => (M j).trace.square (64*(j+1))) atTop (𝓝 0) := by
  intro V hs
  obtain ⟨R,hR,hb⟩ := long_length (fun _ => prediction_nonneg ..) hs
  have hv := trajectory_local hν hk D hp hA
  obtain ⟨M,hm⟩ := mirrors hν hv R
  obtain ⟨C,_,hc⟩ := long_bound hν
  have ht := (hb.const_mul (6*C)).pow 2
  rw [mul_zero,zero_pow (by decide : 2 ≠ 0)] at ht
  refine ⟨R,M,hR,hm,squeeze_zero' (.of_forall fun j => (M j).trace.nonneg hν _) ?_ ht⟩
  filter_upwards [hm,component_local hν hv] with j hj he
  refine (hc (j+1) (Nat.succ_pos j) _ he.1 he.2 _ _ (M j) hj.1 hj.2.1 hj.2.2).trans_eq ?_
  change (6*(mesh j).val * R j * C * prediction (component V j) (j+1))^2 = _
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet
