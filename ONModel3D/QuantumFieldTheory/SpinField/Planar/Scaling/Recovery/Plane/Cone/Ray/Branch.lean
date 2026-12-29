module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Normal.Spread
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Extrapolation across a spatial interval. Split a vector repeatedly into a displacement and a forward difference, stopping at order m on either side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Ray

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {V : E →L[ℂ] E} {x : E} {K : ℝ} {f : E → ℂ}

private theorem split (V : E →L[ℂ] E) (x : E) (a b : ℕ) :
    (V^a) (((1-V)^b) x) = (V^(a+1)) (((1-V)^b) x) + (V^a) (((1-V)^(b+1)) x) := by
  rw [pow_succ V,pow_succ' (1-V),mul_apply_eq_comp,mul_apply_eq_comp,sub_apply,
    one_apply_eq_self,map_sub]
  abel

private theorem right {m : ℕ} (hf : ∀ x y, f (x+y) = f x + f y)
    (hz : ∀ a : ℕ, m ≤ a → f ((V^a) x) = 0)
    (b a : ℕ) (ha : m ≤ a) : f ((V^a) (((1-V)^b) x)) = 0 := by
  induction b generalizing a with
  | zero =>
    rw [pow_zero,one_apply_eq_self]
    exact hz a ha
  | succ b ih =>
    have h := ih a ha
    rw [split V x a b,hf,ih (a+1) (by omega),zero_add] at h
    exact h

private theorem pow_apply (hv : ‖V‖ ≤ 1) (a : ℕ) (y : E) : ‖(V^a) y‖ ≤ ‖y‖ := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ',mul_apply_eq_comp]
    exact (V.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hv).trans ih)

private theorem tree {m : ℕ} (hv : ‖V‖ ≤ 1) (hk : 0 ≤ K)
    (hf : ∀ x y, f (x+y) = f x + f y) (hbound : ∀ y, ‖f y‖ ≤ K * ‖y‖)
    (hz : ∀ a : ℕ, m ≤ a → f ((V^a) x) = 0)
    (a b : ℕ) (hb : b ≤ m) :
    ‖f ((V^a) (((1-V)^b) x))‖ ≤ 2^(2*m-(a+b)) * (K * ‖((1-V)^m) x‖) := by
  by_cases ha : m ≤ a
  · rw [right hf hz b a ha,norm_zero]
    positivity
  rcases hb.eq_or_lt with h|h
  · subst b
    refine (hbound _).trans ((mul_le_mul_of_nonneg_left (pow_apply hv a _) hk).trans ?_)
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  rw [split V x a b,hf]
  refine (norm_add_le _ _).trans ((add_le_add
    (tree hv hk hf hbound hz (a+1) b (by omega))
    (tree hv hk hf hbound hz a (b+1) (by omega))).trans ?_)
  rw [show 2*m-(a+1+b) = 2*m-(a+(b+1)) by omega,
    show 2*m-(a+b) = (2*m-(a+(b+1)))+1 by omega,pow_succ]
  exact le_of_eq (by ring)
termination_by 2*m-(a+b)
decreasing_by all_goals omega

theorem branch {m : ℕ} (hv : ‖V‖ ≤ 1) (hk : 0 ≤ K)
    (hf : ∀ x y, f (x+y) = f x + f y) (hbound : ∀ y, ‖f y‖ ≤ K * ‖y‖)
    (hz : ∀ a : ℕ, m ≤ a → f ((V^a) x) = 0) :
    ‖f x‖ ≤ 4^m * (K * ‖((1-V)^m) x‖) := by
  have he := tree hv hk hf hbound hz 0 0 (Nat.zero_le _)
  simpa only [Nat.zero_add,Nat.sub_zero,pow_zero,one_apply_eq_self,pow_mul (2:ℝ) 2 m,
    show (2:ℝ)^2 = 4 by norm_num] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Ray
end
