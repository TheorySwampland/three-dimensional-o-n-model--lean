module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Ray.Branch
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Ray

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {V : E →L[ℂ] E} {x : E} {K : ℝ} {f : E → ℂ}

private theorem split_step (V : E →L[ℂ] E) (x : E) (a b : ℕ) :
    (V^a) (((1-V)^b) x) = (V^(a+1)) (((1-V)^b) x) + (V^a) (((1-V)^(b+1)) x) := by
  rw [pow_succ V,pow_succ' (1-V),mul_apply_eq_comp,mul_apply_eq_comp,sub_apply,
    one_apply_eq_self,map_sub]
  abel

private theorem boundary_zero {m : ℕ} (hf : ∀ x y, f (x+y) = f x + f y)
    (hz : ∀ a : ℕ, m ≤ a → a ≤ 2*m → f ((V^a) x) = 0)
    (b a : ℕ) (ha : m ≤ a) (hab : a+b ≤ 2*m) : f ((V^a) (((1-V)^b) x)) = 0 := by
  induction b generalizing a with
  | zero =>
    rw [pow_zero,one_apply_eq_self]
    exact hz a ha (by omega)
  | succ b ih =>
    have h := ih a ha (by omega)
    rw [split_step V x a b,hf,ih (a+1) (by omega) (by omega),zero_add] at h
    exact h

private theorem power_contract (hv : ‖V‖ ≤ 1) (a : ℕ) (y : E) : ‖(V^a) y‖ ≤ ‖y‖ := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ',mul_apply_eq_comp]
    exact (V.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hv).trans ih)

private theorem interval_tree {m : ℕ} (hv : ‖V‖ ≤ 1) (hk : 0 ≤ K)
    (hf : ∀ x y, f (x+y) = f x + f y) (hbound : ∀ y, ‖f y‖ ≤ K * ‖y‖)
    (hz : ∀ a : ℕ, m ≤ a → a ≤ 2*m → f ((V^a) x) = 0)
    (a b : ℕ) (ha : a ≤ m) (hb : b ≤ m) :
    ‖f ((V^a) (((1-V)^b) x))‖ ≤ 2^(2*m-(a+b)) * (K * ‖((1-V)^m) x‖) := by
  by_cases hm : m ≤ a
  · rw [boundary_zero hf hz b a hm (by omega),norm_zero]
    positivity
  rcases hb.eq_or_lt with h|h
  · subst b
    refine (hbound _).trans ((mul_le_mul_of_nonneg_left (power_contract hv a _) hk).trans ?_)
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  rw [split_step V x a b,hf]
  refine (norm_add_le _ _).trans ((add_le_add
    (interval_tree hv hk hf hbound hz (a+1) b (by omega) hb)
    (interval_tree hv hk hf hbound hz a (b+1) ha (by omega))).trans ?_)
  rw [show 2*m-(a+1+b) = 2*m-(a+(b+1)) by omega,
    show 2*m-(a+b) = (2*m-(a+(b+1)))+1 by omega,pow_succ]
  exact le_of_eq (by ring)
termination_by 2*m-(a+b)
decreasing_by all_goals omega

/-- The finite-difference bound uses vanishing only at shifts from `m`
through `2*m`. -/
theorem interval {m : ℕ} (hv : ‖V‖ ≤ 1) (hk : 0 ≤ K)
    (hf : ∀ x y, f (x+y) = f x + f y) (hbound : ∀ y, ‖f y‖ ≤ K * ‖y‖)
    (hz : ∀ a : ℕ, m ≤ a → a ≤ 2*m → f ((V^a) x) = 0) :
    ‖f x‖ ≤ 4^m * (K * ‖((1-V)^m) x‖) := by
  have he := interval_tree hv hk hf hbound hz 0 0 (Nat.zero_le _) (Nat.zero_le _)
  simpa only [Nat.zero_add,Nat.sub_zero,pow_zero,one_apply_eq_self,pow_mul (2:ℝ) 2 m,
    show (2:ℝ)^2 = 4 by norm_num] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Ray
end
