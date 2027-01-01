module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Order.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Order
import Mathlib.Analysis.Calculus.DSlope

/-! Strip the support powers from an analytic observation using a bound available only on the punctured real axis. The quotient is analytic on the original disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize

open Reference Finset Filter Metric
open scoped Classical Topology

variable {U : Finset Site} {t : ℂ} {s : ℝ}
    {D : ℂ → ℂ} {a : ℝ → ℂ} {u : ℝ → Finset Site → ℂ}
    {G L : ℂ → Finset Site → ℂ}

open Shield.Order (zero_of_power peel)

variable {f : ℂ → ℂ} {n i : ℕ} {C : ℝ}

def unweight (f : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => f
  | n+1 => unweight (dslope f 0) n

theorem unweight_analytic (h : AnalyticAt ℂ f t) (n : ℕ) :
    AnalyticAt ℂ (unweight f n) t := by
  induction n generalizing f with
  | zero => exact h
  | succ n ih => exact ih (h.dslope _)

theorem unweight_eq (h : AnalyticAt ℂ f 0)
    (hp : ∀ᶠ x : ℝ in 𝓝[≠] 0, ‖f x‖ ≤ C * ‖x‖^n) :
    f = (fun z : ℂ => z^n) * unweight f n := by
  induction n generalizing f with
  | zero =>
    funext z
    rw [unweight,Pi.mul_apply,pow_zero,one_mul]
  | succ n ih =>
    have h₀ := zero_of_power h hp
    have hq : ∀ᶠ x : ℝ in 𝓝[≠] 0, ‖dslope f 0 x‖ ≤ C * ‖x‖^n := by
      filter_upwards [hp,self_mem_nhdsWithin] with x hx hn
      have he : 0 < ‖(x:ℂ)‖ := norm_pos_iff.mpr
        (Complex.ofReal_ne_zero.mpr (show x ≠ 0 from hn))
      apply le_of_mul_le_mul_left _ he
      rw [Shield.Order.peel h₀,Complex.norm_real,mul_left_comm,← pow_succ']
      exact hx
    funext z
    have he := sub_smul_dslope f 0 z
    rw [h₀,sub_zero,sub_zero,smul_eq_mul,ih (h.dslope _) hq,Pi.mul_apply] at he
    rw [unweight,Pi.mul_apply,pow_succ',mul_assoc]
    exact he.symm

theorem silent_coeff (h : AnalyticAt ℂ f 0)
    (hp : ∀ᶠ x : ℝ in 𝓝[≠] 0, ‖f x‖ ≤ C * ‖x‖^n)
    (hi : i < n) : coeff f i = 0 := by
  have hh : AnalyticAt ℂ (fun z : ℂ => z^n) 0 := analyticAt_id.pow _
  rw [unweight_eq h hp,coeff_mul hh (unweight_analytic h n)]
  refine sum_eq_zero fun j hj => ?_
  have hj' : j ≠ n := (lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hj)) hi).ne
  rw [Attach.power_coeff,ite_eq_right hj',zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize
end
