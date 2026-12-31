module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Leibniz
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact cancellation of all positive degrees after pairing the
reverse Taylor series with the moving graph value. Explicit
parameter dependence of the seed is allowed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Finset
open scoped Classical

variable {G V : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Operation G} {r k m n l : ℕ} {T : ℕ → ℕ → G →ₗ[ℝ] ℝ}
    {P : ℕ → ℕ → G}

namespace Operation

theorem Paired.factorial (h : D.Paired r T) (P : ℕ → ℕ → G)
    (hP : ∀ k < r, ∀ m, P (k+1) m = ((m+1:ℕ):ℝ) • D.relax k (P k (m+1)) +
      ∑ i ∈ range (m+1), D.insert k i (P k (m-i))) (hk : k ≤ r) (m : ℕ) :
    m.factorial * readJet T P k m = (m+k).factorial * readJet T P 0 (m+k) := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [h.derivative P hP hk,← mul_assoc,mul_comm (m.factorial:ℝ),
      ← Nat.cast_mul,← Nat.factorial_succ,ih (Nat.le_of_succ_le hk)]
    rw [show m+1+k = m+(k+1) by omega]

theorem Paired.cancel (h : D.Paired r T) (P : ℕ → ℕ → G)
    (hP : ∀ k < r, ∀ m, P (k+1) m = ((m+1:ℕ):ℝ) • D.relax k (P k (m+1)) +
      ∑ i ∈ range (m+1), D.insert k i (P k (m-i))) (hn : n ≤ r) :
    (∑ k ∈ range (n+1), ((-1:ℝ)^k / k.factorial) *
      ∑ i ∈ range (n-k+1), T k (n-k-i) (P k i)) =
        if n = 0 then T 0 0 (P 0 0) else 0 := by
  have he : (∑ k ∈ range (n+1), ((-1:ℝ)^k / k.factorial) * readJet T P k (n-k)) =
      ((-1:ℝ)+1)^n * readJet T P 0 n := by
    rw [add_pow,sum_mul]
    refine sum_congr rfl fun k hk => ?_
    have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
    have hv := h.factorial P hP (hk'.trans hn) (n-k)
    rw [Nat.sub_add_cancel hk'] at hv
    have hc : (n.choose k:ℝ) * k.factorial * (n-k).factorial = n.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk'
    have hm : ((n-k).factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hk₀ : (k.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    rw [← hc] at hv
    rw [one_pow,mul_one,div_mul_eq_mul_div,div_eq_iff hk₀]
    apply mul_right_cancel₀ hm
    rw [mul_assoc,mul_comm (readJet T P k _),hv]
    ring
  refine he.trans ?_
  by_cases h₀ : n = 0
  · subst n
    simp [readJet]
  simp [h₀]

end Operation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
