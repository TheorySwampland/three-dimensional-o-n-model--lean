module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Cancellation
import Mathlib.Tactic.Ring

/-! At a fixed total order use one width schedule for all insertions.
The degree of the chosen microscopic observations is never mixed
with the differentiation index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Finset
open scoped Classical

variable {G V : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Operation G} {r k m n l : ℕ} {T : ℕ → ℕ → G →ₗ[ℝ] ℝ}
    {P : ℕ → ℕ → G}

def weightedRead (T : ℕ → ℕ → G →ₗ[ℝ] ℝ) (P : ℕ → ℕ → ℕ → G)
    (t : ℝ) (a j : ℕ) : ℝ :=
  ∑ l ∈ range (a+1), t^(a-l) *
    ∑ k ∈ range (a-l+1), ((-1:ℝ)^k / k.factorial) * T k j (P l k (a-l-k))

theorem Operation.Paired.collect (h : D.Paired n T) (P : ℕ → ℕ → ℕ → G)
    (hP : ∀ l ≤ n, ∀ k < n, ∀ m, P l (k+1) m =
      ((m+1:ℕ):ℝ) • D.relax k (P l k (m+1)) +
        ∑ i ∈ range (m+1), D.insert k i (P l k (m-i))) (t : ℝ) :
    (∑ a ∈ range (n+1), t^(n-a) * weightedRead T P t a (n-a)) =
      T 0 0 (P n 0 0) := by
  let F (a l k : ℕ) := t^(n-l) * (((-1:ℝ)^k / k.factorial) * T k (n-a) (P l k (a-l-k)))
  refine Eq.trans ?_ ((ordered_sum n F).trans ?_)
  · refine sum_congr rfl fun a ha => ?_
    rw [weightedRead,mul_sum]
    refine sum_congr rfl fun l hl => ?_
    have := mem_range.mp ha
    have := mem_range.mp hl
    rw [← mul_assoc,← pow_add,show n-a+(a-l) = n-l by omega,mul_sum]
  have he (l) (hl : l ≤ n) :
      (∑ k ∈ range (n-l+1), ∑ i ∈ range (n-l-k+1), F (l+k+i) l k) =
        t^(n-l) * (if n-l = 0 then T 0 0 (P l 0 0) else 0) := by
    rw [← h.cancel (P l) (hP l hl) (Nat.sub_le n l),mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold F
    rw [show n-(l+k+i) = n-l-k-i by omega,show l+k+i-l-k = i by omega]
  rw [sum_eq_single_of_mem n (mem_range.mpr (Nat.lt_succ_self _)),he n le_rfl]
  · simp
  intro l hl hln
  have hlt := lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp hl)) hln
  rw [he l hlt.le,ite_eq_right (Nat.sub_pos_of_lt hlt).ne',mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
