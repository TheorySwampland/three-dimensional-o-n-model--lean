module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Neighbor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform growth at every admissible finite depth. The per-leg base
is independent of the degree, and the prefactor may depend on both
the degree and the requested positive exponential allowance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet

open Filter Finset PowerSeries Real

/-- Keep a finite prefactor for small depths. In particular the
threshold for an admissible graph is chosen before the exponent. -/
theorem polynomial_budget {ε D : ℝ} (he : 0 < ε) (hd : 1 ≤ D) (d : ℕ) :
    ∃ A ≥ (1:ℝ), ∀ j n : ℕ, n ≤ j →
      ((n+1:ℝ)*D)^d ≤ A * exp (ε*j) := by
  have ht := (isLittleO_pow_exp_pos_mul_atTop d he).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (ht.bound zero_lt_one)
  let C := (J+2:ℝ)*D
  have hc : 1 ≤ C := one_le_mul_of_one_le_of_one_le
    (by linarith only [Nat.cast_nonneg (α := ℝ) J]) hd
  refine ⟨C^d, one_le_pow₀ hc, fun j n h => ?_⟩
  have h₁ : (n:ℝ) ≤ j := by exact_mod_cast h
  have hD := zero_le_one.trans hd
  have h₀ : 1 ≤ exp (ε*j) := one_le_exp_iff.mpr (by positivity)
  by_cases hu : J < j
  · have hj : 1 ≤ (j:ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.zero_le J |>.trans_lt hu)
    have hsmall := hJ j hu.le
    rw [Function.comp_apply, Function.comp_apply, Real.norm_of_nonneg (exp_pos _).le,
      Real.norm_of_nonneg (by positivity : 0 ≤ (j:ℝ)^d), one_mul] at hsmall
    have hsize : (n+1:ℝ)*D ≤ C*j := by
      unfold C
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (by
        linarith only [h₁, hj, mul_nonneg (Nat.cast_nonneg (α := ℝ) J) (Nat.cast_nonneg j)]) hD
    refine (pow_le_pow_left₀ (by positivity) hsize d).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hsmall (pow_nonneg (zero_le_one.trans hc) _)
  have hj : (j:ℝ) ≤ J := by exact_mod_cast le_of_not_gt hu
  exact (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
    (show (n+1:ℝ) ≤ J+2 by linarith only [hj, h₁]) hD) d).trans
      (le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans hc) _) h₀)

namespace Table

/-- A single constant works for all words of length at most their
depth. The individual-input constant is paid once, regardless of
how many legs are present. -/
theorem envelope {B K ε : ℝ} (hb : 1 ≤ B) (hk : 1 ≤ K) (he : 0 < ε) (k : ℕ) :
    ∃ A ≥ (1:ℝ), ∀ (J : ℕ) (t : Table), t.legs.card ≤ J →
      Subword t.atoms t.q t.legs (fun x i => |coeff 0 (t.leg x i).f|) B →
      (∀ d ≤ k, t.Individual 1 d (4*k) (K * exp (ε*J))) →
      |t.term k| ≤ A * exp (ε*J) * (2*B)^(t.legs.card+1) := by
  obtain ⟨C, hc, hu⟩ := polynomial_budget (D := 48 * (k+1:ℝ)) he
    (by linarith only [Nat.cast_nonneg (α := ℝ) k]) (4*k+1)
  have hCK := one_le_mul_of_one_le_of_one_le hc hk
  refine ⟨C*K, hCK, fun J t hl hs hi => ?_⟩
  have h₁ := zero_le_one.trans hk
  have h₂ := zero_le_one.trans hc
  refine coarse_of_individual hb (by positivity) hs
    (fun d hd => hi d (mem_range_succ_iff.mp hd)) ?_
  refine (mul_le_mul_of_nonneg_right (hu J t.legs.card hl) (by positivity)).trans ?_
  rw [show C*exp (ε*J)*(K*exp (ε*J)) = C*K*exp (ε*J)^2 by ring, mul_pow]
  exact mul_le_mul (le_self_pow₀ hCK (by decide : (4:ℕ) ≠ 0))
    (pow_le_pow_right₀ (one_le_exp_iff.mpr (by positivity)) (by decide : (2:ℕ) ≤ 4))
      (sq_nonneg _) (by positivity)

end Table
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet
