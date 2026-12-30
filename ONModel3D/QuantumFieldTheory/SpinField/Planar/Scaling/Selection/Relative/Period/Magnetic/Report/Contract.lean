module

public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A contraction measured by the sum of a scalar observation
and a small multiple of the ambient norm. The same estimates
make the powers of the derivative summable in the original norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Report

open Filter
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {s : Set E} {L : E →L[ℝ] ℝ} {ε : ℝ}

def gauge (L : E →L[ℝ] ℝ) (ε : ℝ) (x : E) := ‖L x‖ + ε * ‖x‖

structure Contract (f : E → E) (s : Set E) (L : E →L[ℝ] ℝ) (ε : ℝ) : Prop where
  pos : 0 < ε
  closed : IsClosed s
  inside : ∀ x ∈ s, s ∈ 𝓝 (f x)
  gain : ∀ x ∈ s, ∀ y ∈ s, gauge L ε (f x - f y) ≤ 1/2 * gauge L ε (x-y)

namespace Contract

variable (h : Contract f s L ε)
include h

theorem maps : Set.MapsTo f s s := fun x hx => mem_of_mem_nhds (h.inside x hx)

theorem estimate {x y : E} (hx : x ∈ s) (hy : y ∈ s) (n : ℕ) :
    gauge L ε (f^[n] x - f^[n] y) ≤ (1/2)^n * gauge L ε (x-y) := by
  induction n with
  | zero => rw [pow_zero,one_mul]; exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact (h.gain _ (h.maps.iterate n hx) _ (h.maps.iterate n hy)).trans
      (mul_le_mul_of_nonneg_left ih (by norm_num))

theorem decay {x y : E} (hx : x ∈ s) (hy : y ∈ s) (n : ℕ) :
    ‖f^[n] x - f^[n] y‖ ≤ ((‖L‖+ε)/ε * (1/2)^n) * ‖x-y‖ := by
  have he := h.pos
  have hu : gauge L ε (x-y) ≤ (‖L‖+ε)*‖x-y‖ := by
    rw [gauge,add_mul]
    exact add_le_add (L.le_opNorm _) le_rfl
  rw [← mul_le_mul_iff_right₀ he]
  refine ((le_add_of_nonneg_left (norm_nonneg _)).trans (h.estimate hx hy n)).trans
    ((mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq ?_)
  field_simp


variable [CompleteSpace E]

theorem limit {x : E} (hx : x ∈ s) (hc : ∀ y ∈ s, ContinuousAt f y) :
    ∃ y ∈ s, f y = y ∧ Tendsto (fun n => f^[n] x) atTop (𝓝 y) := by
  have hh : CauchySeq (fun n => f^[n] x) := by
    refine SeminormedAddCommGroup.cauchySeq_of_le_geometric
      (C := (‖L‖+ε)/ε * ‖x-f x‖) one_half_lt_one fun n => ?_
    rw [Function.iterate_succ_apply,mul_right_comm]
    exact h.decay hx (h.maps hx) n
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete hh
  have hm := h.closed.mem_of_tendsto hy (Eventually.of_forall fun n => h.maps.iterate n hx)
  refine ⟨y,hm,?_,hy⟩
  apply tendsto_nhds_unique ((hc y hm).tendsto.comp hy)
  exact (hy.comp (tendsto_add_atTop_nat 1)).congr
    (fun n => Function.iterate_succ_apply' f n x)

theorem unit {x : E} (hx : x ∈ s) (hf : f x = x) {T : E →L[ℝ] E}
    (hd : HasFDerivAt f T x) : IsUnit (1-T) := by
  have he := h.pos
  have hi : s ∈ 𝓝 x := hf ▸ h.inside x hx
  have hs : Summable (fun n : ℕ => T^n) := by
    refine (summable_geometric_two.mul_left ((‖L‖+ε)/ε)).of_norm_bounded fun n => ?_
    refine (hd.iterate hf n).le_of_lip' (by positivity) ?_
    filter_upwards [hi] with y hy using h.decay hy hx n
  exact ⟨⟨1-T,∑' n : ℕ, T^n,hs.one_sub_mul_tsum_pow,hs.tsum_pow_mul_one_sub⟩,rfl⟩

end Contract
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Report
end
