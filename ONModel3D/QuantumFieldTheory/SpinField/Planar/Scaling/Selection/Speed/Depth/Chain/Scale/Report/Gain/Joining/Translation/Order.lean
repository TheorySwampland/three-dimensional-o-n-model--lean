module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Window
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! At order k the first step involves at most k new sites. No inverse weight is expanded before restricting the register. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Attach

open Finset Filter Shield.Frontier.Letter
open Real (exp log)
open Joining.Precision.Partition (next count_next added_next free free_disjoint)
open scoped Classical Topology

theorem power_coeff (k m : ℕ) : coeff (fun z : ℂ => z^m) k = if k = m then 1 else 0 := by
  rw [coeff,iteratedDeriv_fun_pow_zero]
  split
  · subst k
    exact inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero m)
  simp

theorem shift_order {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (m k : ℕ) :
    jet ((fun z : ℂ => z^m)*f) k = if m ≤ k then jet f (k-m) else 0 := by
  have hh : AnalyticAt ℂ (fun z : ℂ => z^m) 0 := analyticAt_id.pow _
  rw [jet,coeff_mul hh hf]
  simp only [power_coeff,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_range,Nat.lt_succ_iff]
  split
  · rfl
  exact Complex.zero_re

namespace Launch

variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A]
    {T : Tilt A} {f : Test A} {s B c : ℝ} {m a : ℕ}
    (x : Launch T f s B c m a)

def active (k : ℕ) := x.terms.filter fun V => V.card ≤ k

theorem order (hs : 0 < s) (k : ℕ) :
    jet x.keepValue k = ∑ V ∈ x.active k, jet (x.g V) (k-V.card) := by
  have h (V) (hv : V ∈ x.terms) := x.analytic V hv 0 (Metric.mem_ball_self hs)
  rw [keepValue,jet_sum x.terms (fun V => (fun z : ℂ => z^V.card)*x.g V)
    (fun V hv => (analyticAt_id.pow _).mul (h V hv)),active,sum_filter]
  exact sum_congr rfl fun V hv => shift_order (h V hv) V.card k

end Launch

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Attach
end
