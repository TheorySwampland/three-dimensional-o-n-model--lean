module

public import ONModel3D.StatisticalMechanics.Prism.Convex
import MaximalCorrelation.Covariance
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Ring

/-! Rayleigh bounds from free partition growth, ising-ii/center.md,
lines 3–7, and lateral.md, lines 18–24. Symmetry and Cauchy–Schwarz
double the length at each step. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Lateral

open MeasureTheory Prism
open QFTInfra.LatticeMaximalCorrelation (sq_le_of_quadratic)

private theorem le_of_doubling {a : ℕ → ℝ} {c D : ℝ} (hc : 0 < c)
    (h₀ : 0 ≤ a 0) (hs : ∀ n, (a n)^2 ≤ a 0 * a (n + n))
    (hb : ∀ n, a n ≤ D * c^n) : a 1 ≤ c * a 0 := by
  rcases h₀.eq_or_lt with hzero | hp
  · have hz := hs 1
    rw [← hzero, zero_mul] at hz
    rw [← hzero, mul_zero, sq_eq_zero_iff.mp (le_antisymm hz (sq_nonneg _))]
  by_contra! h
  let d := a 1 / a 0
  have hd : c < d := (lt_div_iff₀ hp).mpr h
  have hpow (j : ℕ) : a 0 * d^(2^j : ℕ) ≤ a (2^j) := by
    induction j with
    | zero =>
      rw [pow_zero, pow_one]
      exact le_of_eq (mul_div_cancel₀ _ hp.ne')
    | succ j ih =>
      apply le_of_mul_le_mul_left _ hp
      calc
        _ = (a 0 * d^(2^j : ℕ))^2 := by rw [pow_succ, pow_mul, mul_pow]; ring
        _ ≤ (a (2^j))^2 := pow_le_pow_left₀ (mul_nonneg hp.le
          (pow_nonneg (hc.trans hd).le _)) ih _
        _ ≤ _ := by rw [pow_succ (2 : ℕ) j, Nat.mul_two]; exact hs _
  have hdc : 1 < d / c := (one_lt_div hc).mpr hd
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (D / a 0) hdc
  have hlt := hn.trans_le (pow_le_pow_right₀ hdc.le n.lt_two_pow_self.le)
  rw [div_pow, div_lt_div_iff₀ hp (pow_pos hc _), mul_comm _ (a 0)] at hlt
  exact hlt.not_ge ((hpow n).trans (hb _))

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X] [T2Space X]
    (A : Transfer X)

omit [SecondCountableTopology X] [T2Space X] in
theorem pairing_sq_le (f g : C(X, ℝ)) :
    A.pairing f g ^ 2 ≤ A.pairing f f * A.pairing g g := by
  apply sq_le_of_quadratic
  intro t
  have h : 0 ≤ A.pairing (t • f + g) (t • f + g) :=
    integral_nonneg fun _ => mul_self_nonneg _
  rw [A.pairing_line_left, A.pairing_line_right, A.pairing_line_right,
    A.pairing_symm g f] at h
  exact h.trans_eq (by ring)

omit [SecondCountableTopology X] [T2Space X] in
private theorem pairing_domination {f g u v : C(X, ℝ)} {C D : ℝ}
    (hf : ∀ x, |f x| ≤ C * u x) (hg : ∀ x, |g x| ≤ D * v x) :
    |A.pairing f g| ≤ C * D * A.pairing u v := by
  have hi : Integrable (fun x => u x * v x) A.ρ :=
    (u.continuous.mul v.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [Transfer.pairing, Transfer.pairing, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) (hi.const_mul _) (ae_of_all _ fun x => ?_))
  change |f x * g x| ≤ C * D * (u x * v x)
  rw [abs_mul, mul_mul_mul_comm C]
  exact mul_le_mul (hf x) (hg x) (abs_nonneg _) ((abs_nonneg _).trans (hf x))

private theorem pairing_iterate (n : ℕ) (f g : C(X, ℝ)) :
    A.pairing (A.evolve^[n] f) g = A.pairing f (A.evolve^[n] g) := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← A.evolve_symm, ih, Function.iterate_succ_apply]

private theorem iterate_domination {f : C(X, ℝ)} {C : ℝ} (hf : ∀ x, |f x| ≤ C * A.b x)
    (n : ℕ) (x : X) : |(A.evolve^[n] f) x| ≤ C * A.state n x := by
  induction n generalizing x with
  | zero => rw [A.state_zero]; exact hf x
  | succ n ih =>
    have ht (y : X) : |A.T x y| ≤ 1 * A.T x y := by rw [abs_of_pos (A.T_pos x y), one_mul]
    rw [Function.iterate_succ_apply', A.state_succ]
    exact (pairing_domination A ht ih).trans_eq (by rw [one_mul]; rfl)

theorem rayleigh_le {c : ℝ} (hc : 0 < c)
    (hp : ∀ n, A.partition n ≤ A.partition 0 * c^n) (f : C(X, ℝ)) :
    A.pairing f (A.evolve f) ≤ c * A.pairing f f := by
  let g : C(X, ℝ) := ⟨fun x => f x / A.b x,
    f.continuous.div A.b.continuous (fun x => (A.b_pos x).ne')⟩
  have hf (x) : |f x| ≤ ‖g‖ * A.b x := by
    have h := g.norm_coe_le_norm x
    change ‖f x / A.b x‖ ≤ ‖g‖ at h
    rwa [Real.norm_eq_abs, abs_div, abs_of_pos (A.b_pos x), div_le_iff₀ (A.b_pos x)] at h
  let a (n : ℕ) := A.pairing f (A.evolve^[n] f)
  have h₀ : 0 ≤ a 0 := integral_nonneg fun _ => mul_self_nonneg _
  have hs (n) : (a n)^2 ≤ a 0 * a (n + n) := by
    have h := pairing_sq_le A f (A.evolve^[n] f)
    rw [pairing_iterate A n f, ← Function.iterate_add_apply] at h
    exact h
  have hb (n) : a n ≤ (‖g‖ * ‖g‖ * A.partition 0) * c^n := by
    refine (le_abs_self _).trans ((pairing_domination A hf (iterate_domination A hf n)).trans ?_)
    rw [mul_assoc (‖g‖ * ‖g‖)]
    exact mul_le_mul_of_nonneg_left (hp n) (mul_self_nonneg _)
  exact le_of_doubling hc h₀ hs hb

end QFTModel.ONModel3D.StatisticalMechanics.Lateral
end
