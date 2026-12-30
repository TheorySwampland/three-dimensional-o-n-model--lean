module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Mix.Estimate
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the fourth power of a real scale as the cost of preparation.
This absorbs the logarithmic loss and leaves a cubic error bound,
also for differences of two prepared vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read

open Real

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω x y : H} {A B C s : ℝ}

structure Fit (M : VonNeumannAlgebra H) (Ω x : H) (A s : ℝ) (Y : H →L[ℂ] H) : Prop where
  remote : Y ∈ M.commutant
  norm : ‖Y‖ ≤ exp (A*s^4)
  error : s^3 * ‖x-Y Ω‖ ≤ A

structure Available (M : VonNeumannAlgebra H) (Ω x : H) (A : ℝ) : Prop where
  one : 1 ≤ A
  at_scale : ∀ s : ℝ, 1 ≤ s → ∃ Y, Fit M Ω x A s Y

theorem available (hC : 0 < C) (h : ∀ k : ℕ, 1 ≤ k →
    ∃ Y ∈ M.commutant, ‖Y‖ ≤ exp (C*k) ∧ ‖x-Y Ω‖ ≤ C*(1+log k)/k) :
    Available M Ω x (1+6*C) := by
  refine ⟨le_add_of_nonneg_right (by positivity),fun s hs => ?_⟩
  let k := ⌈s^4⌉₊
  have hs' := zero_lt_one.trans_le hs
  have h₁ : 1 ≤ s^4 := one_le_pow₀ hs
  have h₂ : s^4 ≤ (k:ℝ) := Nat.le_ceil _
  have h₃ : (k:ℝ) ≤ 2*s^4 := by
    have h₄ : (k:ℝ) < s^4 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [h₁,h₄]
  have hk := h₁.trans h₂
  have ht := zero_lt_one.trans_le hk
  obtain ⟨Y,hY,hn,he⟩ := h k (by exact_mod_cast hk)
  refine ⟨Y,hY,hn.trans (exp_le_exp.mpr ?_),?_⟩
  · linarith only [mul_le_mul_of_nonneg_left h₃ hC.le,mul_pos hC (pow_pos hs' 4),h₁]
  have hl : 1 + log k ≤ 6*s := by
    have hl₀ := Real.log_le_log ht h₃
    rw [log_mul two_ne_zero (pow_pos hs' 4).ne',log_pow] at hl₀
    push_cast at hl₀
    linarith only [hl₀,hs,log_le_sub_one_of_pos two_pos,log_le_sub_one_of_pos hs']
  refine (mul_le_mul_of_nonneg_left he (pow_nonneg hs'.le 3)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ ht]
  calc
    _ ≤ s^3 * (C*(6*s)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl hC.le)
      (pow_nonneg hs'.le 3)
    _ = 6*C*s^4 := by ring
    _ ≤ (1+6*C)*k := mul_le_mul (le_add_of_nonneg_left one_pos.le) h₂
      (pow_nonneg hs'.le _) (by positivity)

theorem exp_pair_le (hb : B ≤ A) : exp A + exp B ≤ exp (A+1) := by
  rw [exp_add]
  have h : 2 ≤ exp 1 := by simpa only [one_add_one_eq_two] using add_one_le_exp 1
  exact (add_le_add le_rfl (exp_le_exp.mpr hb)).trans (by
    rw [← mul_two]
    exact mul_le_mul_of_nonneg_left h (exp_pos _).le)

theorem Available.mono (h : Available M Ω x A) (hab : A ≤ B) : Available M Ω x B := by
  refine ⟨h.one.trans hab,fun s hs => ?_⟩
  obtain ⟨Y,hY⟩ := h.at_scale s hs
  exact ⟨Y,hY.remote,hY.norm.trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hab (by positivity))),hY.error.trans hab⟩

theorem Available.sub (hx : Available M Ω x A) (hy : Available M Ω y A) :
    Available M Ω (x-y) (2*A) := by
  refine ⟨by linarith only [hx.one],fun s hs => ?_⟩
  obtain ⟨Y,hY⟩ := hx.at_scale s hs
  obtain ⟨Z,hZ⟩ := hy.at_scale s hs
  have ha := one_le_mul_of_one_le_of_one_le hx.one (one_le_pow₀ hs (n := 4))
  refine ⟨Y-Z,sub_mem hY.remote hZ.remote,?_,?_⟩
  · exact (norm_sub_le _ _).trans ((add_le_add hY.norm hZ.norm).trans
      ((exp_pair_le le_rfl).trans (exp_le_exp.mpr (by linarith only [ha]))))
  · have he : x-y-(Y-Z) Ω = (x-Y Ω)-(y-Z Ω) := by
      rw [sub_apply]
      abel
    rw [he]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _)
      (pow_nonneg (zero_le_one.trans hs) 3)).trans ?_
    rw [mul_add,two_mul]
    exact add_le_add hY.error hZ.error

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read
end
