module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response.Field.Mark

/-! Labelled expansion of a power of a real magnetic reading.
The off-diagonal binomial terms vanish against every neutral local
cosine, also when arbitrary lattice labels coincide. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response.Field

open PhaseDiagram Synchronous Window
open scoped ComplexConjugate

variable {d R j k : ℕ} {β : ℝ} {p : XY.Charge Site}

abbrev Weight (d R : ℕ) := ↥(box (side d R)) → ℂ

def phase (w : Weight d R) (σ : SpinConfiguration 2) : ℂ :=
  ∑ i, w i * (XY.point (σ i.val) : ℂ)

def coef (w : Weight d R) (P : Tuple d R k) : ℂ := ∏ i, w (P i)

def word (w : Weight d R) (j k : ℕ) : Reading :=
  ∑ P : Tuple d R j, ∑ N : Tuple d R k,
    atom (Wick.leg Subtype.val P / Wick.leg Subtype.val N) (coef w P * conj (coef w N))

private theorem eval_leg (P : Tuple d R k) (u : Site → Circle) :
    (Wick.leg Subtype.val P u : ℂ) = ∏ i, (u (P i).val : ℂ) := by
  induction k with
  | zero =>
    rw [Wick.leg, Fin.prod_univ_zero, Fin.prod_univ_zero]
    exact Circle.coe_one
  | succ k ih =>
    rw [Wick.leg_succ, Fin.prod_univ_succ]
    change ((u (P 0).val * Wick.leg Subtype.val (P ∘ Fin.succ) u : Circle) : ℂ) = _
    rw [Circle.coe_mul, ih]
    rfl

theorem word_apply (w : Weight d R) (j k : ℕ) (σ : SpinConfiguration 2) :
    word w j k σ = ((phase w σ)^j * conj ((phase w σ)^k)).re := by
  rw [phase, Fintype.sum_pow, Fintype.sum_pow, map_sum, Finset.sum_mul_sum, Complex.re_sum]
  simp only [word, ContinuousMap.sum_apply, atom_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun N _ => ?_
  let u := XY.points Site σ
  change (coef w P * conj (coef w N) *
    ((Wick.leg Subtype.val P u / Wick.leg Subtype.val N u : Circle) : ℂ)).re = _
  rw [div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj, eval_leg, eval_leg,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib, map_mul]
  change _ = (coef w P * (∏ i, (u (P i).val : ℂ)) *
    (conj (coef w N) * conj (∏ i, (u (N i).val : ℂ)))).re
  rw [mul_mul_mul_comm (coef w P) (conj (coef w N))]

private theorem flip_pair (h : j ≠ k) (P : Tuple d R j) (N : Tuple d R k) :
    ∃ a : Circle, (((Wick.leg Subtype.val P / Wick.leg Subtype.val N : XY.Charge Site)
      (fun _ => a)) : ℂ) = -1 := by
  let m : ℤ := (j:ℤ) - k
  have hm : m ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  let a := Circle.exp (Real.pi / (m:ℝ))
  refine ⟨a, ?_⟩
  have he : ((a ^ m : Circle) : ℂ) = -1 := by
    unfold a
    rw [← Circle.exp_intCast_mul, mul_div_cancel₀ _ (by exact_mod_cast hm),
      Circle.coe_exp, Complex.exp_pi_mul_I]
  change (((Wick.leg Subtype.val P (fun _ => a) / Wick.leg Subtype.val N (fun _ => a)
    : Circle)) : ℂ) = -1
  rw [← he, div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj, eval_leg, eval_leg,
    show m = (j:ℤ) - k from rfl, zpow_sub, zpow_natCast, zpow_natCast,
    Circle.coe_mul, Circle.coe_inv_eq_conj, Circle.coe_pow, Circle.coe_pow]
  simp

theorem unbalanced (hβ : 0 ≤ β) (hp : ∀ z : Circle, p (fun _ => z) = 1)
    (w : Weight d R) (h : j ≠ k) : mark β p (word w j k) = 0 := by
  simp only [word, map_sum]
  refine Finset.sum_eq_zero fun P _ => Finset.sum_eq_zero fun N _ => ?_
  obtain ⟨_, ha⟩ := flip_pair h P N
  exact mark_zero hβ hp _ _ ha

def realPower (w : Weight d R) (m : ℕ) : Reading :=
  ∑ j ∈ Finset.range (m+1), ((m.choose j : ℝ) / 2^m) • word w j (m-j)

theorem realPower_apply (w : Weight d R) (m : ℕ) (σ : SpinConfiguration 2) :
    realPower w m σ = (phase w σ).re^m := by
  let z := phase w σ
  have he := congrArg Complex.re (add_pow z (conj z) m)
  rw [Complex.add_conj, ← Complex.ofReal_pow, Complex.ofReal_re, mul_pow, Complex.re_sum] at he
  simp only [realPower, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, word_apply]
  apply mul_left_cancel₀ (by positivity : (2:ℝ)^m ≠ 0)
  rw [show (phase w σ).re = z.re from rfl, he, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, mul_div_cancel₀ _ (by positivity : (2:ℝ)^m ≠ 0),
    map_pow, ← Complex.ofReal_natCast, Complex.re_mul_ofReal, mul_comm]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response.Field
end
