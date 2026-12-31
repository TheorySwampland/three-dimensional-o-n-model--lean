module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Axial.Drop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Reference.Test
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integration by parts at the actual jumps of the rounded
magnetic length. The signed weights need not have mass one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Axial

open NonGaussian Real MeasureTheory Set Filter
open Threshold (axial axial_pos)
open Window.Ramp.Budget.Plan.Scale (State)
open Rigid.Special.Source.Reference (Test)
open scoped Topology

variable {ν : State} {j : ℝ → ℝ} {n N : ℕ} {t v : ℝ}

def edge (t : ℝ) (n : ℕ) := t - log n

theorem edge_le (hn : 0 < n) : edge t n ≤ v ↔ width (t-v) ≤ n := by
  rw [edge,width,Nat.ceil_le,← Real.le_log_iff_exp_le (Nat.cast_pos.mpr hn)]
  constructor <;> intro h <;> linarith only [h]

theorem edge_anti (hn : 0 < n) (hN : n ≤ N) (t : ℝ) : edge t N ≤ edge t n :=
  sub_le_sub_left (log_le_log (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr hN)) _

theorem level_jump (hν : IsFreeBoundaryState betaChi ν)
    (hl : 2 ≤ width (t-v)) (hr : width (t-v) ≤ N) :
    level ν (t-v) = log (axial ν N / 2) +
      ∑ n ∈ Finset.Ico 2 N, (Ici (edge t n)).indicator (fun _ => drop ν n) v := by
  let k := width (t-v)
  have h : (∑ n ∈ Finset.Ico 2 N, (Ici (edge t n)).indicator (fun _ => drop ν n) v) =
      ∑ n ∈ Finset.Ico k N, drop ν n := by
    rw [show Finset.Ico k N = (Finset.Ico 2 N).filter (fun n => k ≤ n) by
      ext i
      simp only [Finset.mem_Ico,Finset.mem_filter]
      change 2 ≤ k at hl
      omega,Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hp : 0 < n := lt_of_lt_of_le (by decide) (Finset.mem_Ico.mp hn).1
    simp only [indicator,mem_Ici,edge_le hp,k]
  rw [h,level,log_div (axial_pos hν _).ne' two_ne_zero,
    log_div (axial_pos hν _).ne' two_ne_zero]
  have he := Finset.sum_Ico_sub (fun i => -log (axial ν i)) hr
  simp only [neg_sub_neg] at he
  unfold k drop
  rw [he]
  ring

theorem smooth_jump (hν : IsFreeBoundaryState betaChi ν)
    (h : Test j)
    (hl : 2 ≤ width (t-1)) (hr : width (t+1) ≤ N) :
    smooth ν (deriv j) t = -∑ n ∈ Finset.Ico 2 N, j (edge t n) * drop ν n := by
  have hi := h.derivative.integrable
  have hd := h.regular.differentiable (by simp)
  have ht : Tendsto j atTop (𝓝 0) := tendsto_const_nhds.congr' (by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with v hv
    exact (h.support v (hv.trans_le (le_abs_self v))).symm)
  have h₀ := h.zero
  let g := fun n : ℕ => (Ici (edge t n)).indicator (fun v => deriv j v * drop ν n)
  have hg (n : ℕ) : Integrable (g n) := (hi.mul_const _).indicator measurableSet_Ici
  have he (v : ℝ) : deriv j v * level ν (t-v) =
      deriv j v * log (axial ν N / 2) + ∑ n ∈ Finset.Ico 2 N, g n v := by
    by_cases hv : 1 < |v|
    · simp [g,h.derivative.support v hv,indicator]
    have h := abs_le.mp (not_lt.mp hv)
    rw [level_jump hν (hl.trans (width_mono (by linarith only [h.2] : t-1 ≤ t-v)))
      ((width_mono (by linarith only [h.1] : t-v ≤ t+1)).trans hr),mul_add,Finset.mul_sum]
    simp only [g,indicator,mul_ite,mul_zero]
  simp only [smooth_eq,he]
  rw [integral_add (hi.mul_const _) (integrable_finsetSum _ (fun n _ => hg n)),
    integral_mul_const,h₀,zero_mul,zero_add,integral_finsetSum _ (fun n _ => hg n),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold g
  rw [integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,
    integral_mul_const,integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun x _ => (hd x).hasDerivAt) hi.integrableOn ht,zero_sub,neg_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Axial
end
