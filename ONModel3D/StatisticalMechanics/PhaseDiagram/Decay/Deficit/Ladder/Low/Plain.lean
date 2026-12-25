module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.End
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Drift
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith

/-! The square norm of the rows of the replies against columns with their own ends and
weights, with one restriction. See positive/pinch.md (8) and positive/insert.md, the low matrices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open Matrix Finset Schatten

variable {V Z C n : Type} [Fintype V] [DecidableEq V] [Fintype Z] [Fintype C] [DecidableEq C]
  [Fintype n] [DecidableEq n] {K m N : ℕ}

omit [Fintype V] [DecidableEq V] [Fintype Z] [DecidableEq n] in
/-- Columns which repeat with weights of square sum at most one do not raise a sum. -/
theorem sum_lift_le {c : n → ℝ} {p : n → C} (hc : ∀ x, ∑ a with p a = x, c a ^ 2 ≤ 1) {f : C → ℝ}
    (hf : ∀ x, 0 ≤ f x) : ∑ a, c a ^ 2 * f (p a) ≤ ∑ x, f x := by
  rw [← sum_fiberwise univ p fun a => c a ^ 2 * f (p a)]
  refine sum_le_sum fun x _ => ?_
  have h5 : ∑ a with p a = x, c a ^ 2 * f (p a) = (∑ a with p a = x, c a ^ 2) * f x := by
    rw [sum_mul]
    exact sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]
  rw [h5]
  exact mul_le_of_le_one_left (hf x) (hc x)

omit [DecidableEq V] in
theorem endRows_two (step : V × Fin m ≃ Fin K) (start : V → Fin m → ℕ)
    (hb : ∀ x u, start x u ≤ (step (x,u)).val) (hN : ∀ x u, (step (x,u)).val < start x u + N)
    {θ γ : Fin K → ℝ} {l : ℝ} (hl : 0 ≤ l) (hg : ∀ k, (θ k * γ k)^2 ≤ l / m) (hθ : ∀ k, |θ k| ≤ 2)
    (κ : ℕ → Matrix (V × Z) C ℝ) (δ : Fin K → Z → C → ℝ) (alive : Fin K × Z → Prop)
    [DecidablePred alive] {s : ℕ} (hs : ∀ q, alive q → q.1.val < s) (e : n → ℕ) (c : n → ℝ) (p : n → C)
    (hc : ∀ x, ∑ a with p a = x, c a ^ 2 ≤ 1) (T : Fin m → Matrix (V × Z) C ℝ)
    (hT : ∀ x u z a, (step (x,u)).val < e a → alive (step (x,u),z) →
      T u (x,z) (p a) = κ (start x u) (x,z) (p a)) (P : Z → C → Prop) :
    norm 2 (keep (fun (q : Fin K × Z) a => P q.2 (p a)) (endRows step θ γ κ δ alive e c p)) ≤
      √l * root (fun u => norm 2 (keep (fun (q : V × Z) x => P q.2 x) (T u))) +
        √(l / m * (N^2 * ∑ j ∈ range s, ∑ q, ∑ x, (κ (j+1) q x - κ j q x)^2)) +
          2 * norm 2 (keep (fun (q : Fin K × Z) x => P q.2 x ∧ alive q)
            (Matrix.of fun q x => δ q.1 q.2 x)) := by
  classical
  have hlm : 0 ≤ l / m := div_nonneg hl (Nat.cast_nonneg m)
  let κ' : ℕ → Matrix (V × Z) n ℝ := fun k => Matrix.of fun q a =>
    if P q.2 (p a) then c a * κ k q (p a) else 0
  let w : Fin K → ℝ := fun k => θ k * γ k
  let A := rowsAt step w κ' e alive
  let S := rowsStart step start w κ' e alive
  let E : Matrix (Fin K × Z) n ℝ := Matrix.of fun q a => if q.1.val < e a ∧ alive q ∧ P q.2 (p a) then
    c a * (θ q.1 * δ q.1 q.2 (p a)) else 0
  have h1 : keep (fun (q : Fin K × Z) a => P q.2 (p a)) (endRows step θ γ κ δ alive e c p) =
      S + (A - S) + E := by
    rw [add_sub_cancel]
    refine Matrix.ext fun q a => ?_
    simp only [keep, endRows, A, E, rowsAt, κ', w, of_apply, Matrix.add_apply]
    by_cases h2 : P q.2 (p a) <;> by_cases h3 : q.1.val < e a <;> by_cases h4 : alive q <;>
      simp only [h2, h3, h4, and_self, and_true, and_false, ite_true, ite_false, mul_zero, add_zero]
    ring
  have hS : norm 2 S ≤ √l * root fun u => norm 2 (keep (fun (q : V × Z) x => P q.2 x) (T u)) := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) (root_nonneg _)) ?_
    rw [mul_pow, Real.sq_sqrt hl, root_sq, norm_two_sq, Fintype.sum_prod_type, ← Equiv.sum_comp step,
      Fintype.sum_prod_type, sum_comm]
    simp only [norm_two_sq]
    rw [← mul_div_assoc, mul_div_right_comm, mul_sum]
    refine sum_le_sum fun u _ => ?_
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun z _ => ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_lift_le hc (f := fun y =>
      keep (fun (q : V × Z) x => P q.2 x) (T u) (x,z) y ^ 2) fun y => sq_nonneg _) hlm)
    rw [mul_sum]
    refine sum_le_sum fun a _ => ?_
    have h2 := mul_le_mul_of_nonneg_right (hg (step (x,u))) (sq_nonneg (c a * T u (x,z) (p a)))
    have h3 : 0 ≤ l / m * (c a ^ 2 * keep (fun (q : V × Z) x => P q.2 x) (T u) (x,z) (p a) ^ 2) :=
      mul_nonneg hlm (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    simp only [S, rowsStart, rowsAt, of_apply, Fin.isLt, dite_true, Fin.eta, Equiv.symm_apply_apply,
      κ', w]
    by_cases h4 : (step (x,u)).val < e a ∧ alive (step (x,u),z)
    · by_cases h5 : P z (p a)
      · rw [ite_eq_left h4, ite_eq_left h5, ← hT x u z a h4.1 h4.2]
        simp only [keep, of_apply, h5, ite_true]
        linarith
      · rw [ite_eq_left h4, ite_eq_right h5, mul_zero, zero_pow two_ne_zero]
        exact h3
    · rw [ite_eq_right h4, zero_pow two_ne_zero]
      exact h3
  have hA : norm 2 (A - S) ≤ √(l / m * (N^2 * ∑ j ∈ range s, ∑ q, ∑ x, (κ (j+1) q x - κ j q x)^2)) := by
    refine Real.le_sqrt_of_sq_le ((change_le step start hb hN hl hg κ' e alive (τ := s)
      fun q hq => (hs q hq).le).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (sum_le_sum fun j _ => sum_le_sum fun q _ => ?_) (sq_nonneg _)) hlm))
    refine le_trans (sum_le_sum fun a _ => ?_) (sum_lift_le hc (f := fun y =>
      (κ (j+1) q y - κ j q y)^2) fun y => sq_nonneg _)
    simp only [κ', of_apply]
    split_ifs
    · exact le_of_eq (by ring)
    · rw [sub_self, zero_pow two_ne_zero]; positivity
  have hE : norm 2 E ≤ 2 * norm 2 (keep (fun (q : Fin K × Z) x => P q.2 x ∧ alive q)
      (Matrix.of fun q x => δ q.1 q.2 x)) := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg zero_le_two (norm_nonneg 2 _)) ?_
    rw [mul_pow, norm_two_sq, norm_two_sq, mul_sum]
    refine sum_le_sum fun q _ => ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_lift_le hc (f := fun x =>
      keep (fun (q : Fin K × Z) x => P q.2 x ∧ alive q) (Matrix.of fun q x => δ q.1 q.2 x) q x ^ 2)
        fun x => sq_nonneg _) (by norm_num : (0:ℝ) ≤ 2^2))
    rw [mul_sum]
    refine sum_le_sum fun a _ => ?_
    have h9 : θ q.1 ^ 2 ≤ 2^2 := sq_le_sq' (abs_le.mp (hθ q.1)).1 (abs_le.mp (hθ q.1)).2
    have h10 := mul_le_mul_of_nonneg_right h9 (sq_nonneg (c a * δ q.1 q.2 (p a)))
    have h11 := sq_nonneg (c a * δ q.1 q.2 (p a))
    simp only [keep, E, of_apply]
    by_cases h2 : P q.2 (p a) <;> by_cases h3 : q.1.val < e a <;> by_cases h4 : alive q <;>
      simp only [h2, h3, h4, and_self, and_true, and_false, ite_true, ite_false] <;> nlinarith
  rw [h1]
  have t0 : (1:ℝ) < 2 := by norm_num
  exact (Schatten.norm_add_le t0 _ _).trans (add_le_add ((Schatten.norm_add_le t0 _ _).trans
    (add_le_add hS hA)) hE)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end
