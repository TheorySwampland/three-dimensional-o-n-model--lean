module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Summation
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Test a formal cross identity at any common point of convergence. Both the Cauchy product and division use the actual vacuum of each graph space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc

open Network Network.Flow Finset Filter Metric
open Scaling.Selection.Letter.Period.Magnetic (N)
open scoped Classical Topology

variable {f g a b : ℂ → ℂ} {s C : ℝ} {t : ℂ}

variable {p q u v : ℕ → ℝ} {P Q U V : ℂ}

def paired (p q : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ range (n+1), p i * q (n-i)

theorem product
    (hf : HasSum (fun i => (p i : ℂ) * t^i) P)
    (hg : HasSum (fun i => (q i : ℂ) * t^i) Q) :
    HasSum (fun n => (paired p q n : ℂ) * t^n) (P * Q) := by
  have hm := hasSum_sum_range_mul_of_summable_norm hf.summable.norm hg.summable.norm
  rw [hf.tsum_eq,hg.tsum_eq] at hm
  refine hm.congr_fun fun n => ?_
  rw [paired,Complex.ofReal_sum,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hn := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [Complex.ofReal_mul,mul_mul_mul_comm,← pow_add,Nat.add_sub_of_le hn]

theorem cross_series
    (hp : HasSum (fun i => (p i : ℂ) * t^i) P)
    (hq : HasSum (fun i => (q i : ℂ) * t^i) Q)
    (hu : HasSum (fun i => (u i : ℂ) * t^i) U)
    (hv : HasSum (fun i => (v i : ℂ) * t^i) V)
    (he : ∀ n, paired p v n = paired q u n) :
    P * V = Q * U := by
  have h := product hp hv
  rw [show paired p v = paired q u from funext he] at h
  exact h.unique (product hq hu)

theorem ratio_series
    (hp : HasSum (fun i => (p i : ℂ) * t^i) P)
    (hq : HasSum (fun i => (q i : ℂ) * t^i) Q)
    (hu : HasSum (fun i => (u i : ℂ) * t^i) U)
    (hv : HasSum (fun i => (v i : ℂ) * t^i) V)
    (he : ∀ n, paired p v n = paired q u n) (hu' : U ≠ 0) (hv' : V ≠ 0) :
    P / U = Q / V :=
  (div_eq_div_iff hu' hv').mpr (cross_series hp hq hu hv he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc
end
