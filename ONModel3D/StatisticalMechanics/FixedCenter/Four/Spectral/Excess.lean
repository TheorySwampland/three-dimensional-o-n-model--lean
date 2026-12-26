module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Information.Expectation
import Mathlib.Tactic

/-! Exponential upper bound for the excess of a bounded square. The two
subgaussian terms need no independence, and a square-integrable remainder
is charged only through its second moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral

open Information

variable {Ω : Type} [TopologicalSpace Ω] {r L C t z p d : ℝ} {F : Ω → ℝ}

private def guardExp (t z x : ℝ) : ℝ :=
  Real.exp (-(z*t)) * (Real.exp (z*x) + Real.exp (-z*x))

private theorem continuous_guard (t z : ℝ) (hF : Continuous F) :
    Continuous (fun ω => guardExp t z (F ω)) :=
  (((hF.const_mul z).rexp.add (hF.const_mul (-z)).rexp).const_mul _)

private theorem guard_nonneg (t z x : ℝ) : 0 ≤ guardExp t z x := by
  unfold guardExp
  positivity

private theorem guard_le (E : Expectation Ω) (hF : Continuous F) (ht : 8*t^2 = L/r)
    (hr : 0 < r) (hC : 0 < C) (hz : z = t*r/(2*C))
    (hf : ∀ u, E (fun ω => Real.exp (u * F ω)) ≤ Real.exp (C*u^2/r)) :
    E (fun ω => guardExp t z (F ω)) ≤ 2 * Real.exp (-(L/(32*C))) := by
  have he : -(z*t) + C*z^2/r = -(L/(32*C)) := by
    rw [hz]
    rw [eq_div_iff hr.ne'] at ht
    rw [← ht]
    field_simp
    ring
  unfold guardExp
  erw [E.mul _ ((hF.const_mul z).rexp.add (hF.const_mul (-z)).rexp),
    E.add (hF.const_mul z).rexp (hF.const_mul (-z)).rexp]
  refine (mul_le_mul_of_nonneg_left (add_le_add (hf z) (hf (-z))) (Real.exp_pos _).le).trans_eq ?_
  rw [neg_sq, mul_add, ← Real.exp_add, he, two_mul]

private theorem guard_ge {x : ℝ} (hx : t ≤ |x|) (hz : 0 ≤ z) : 1 ≤ guardExp t z x := by
  have he : 1 ≤ Real.exp (-(z*t)) * Real.exp (z*|x|) := by
    rw [← Real.exp_add, Real.one_le_exp_iff]
    linarith only [mul_le_mul_of_nonneg_left hx hz]
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  rw [abs_of_nonpos hx, mul_neg, neg_mul]
  exact le_add_of_nonneg_left (Real.exp_pos _).le

private theorem excess_point {w x y m q : ℝ} (hw : |w| ≤ 1) (he : |w-x-y-q*m| ≤ d)
    (hz : 0 ≤ z) :
    max (w^2 - 8*t^2) 0 ≤
      4*d^2 + 4*q^2*m^2 + (guardExp t z x + guardExp t z y) := by
  have ha := guard_nonneg t z x
  have hb := guard_nonneg t z y
  have hv : 0 ≤ 4*d^2 + 4*q^2*m^2 := by positivity
  have hw1 := pow_le_pow_left₀ (abs_nonneg _) hw 2
  rw [sq_abs, one_pow] at hw1
  refine max_le ?_ (add_nonneg hv (add_nonneg ha hb))
  rcases le_total t |x| with hx | hx
  · linarith only [hv,hb,guard_ge hx hz,hw1,sq_nonneg t]
  rcases le_total t |y| with hy | hy
  · linarith only [hv,ha,guard_ge hy hz,hw1,sq_nonneg t]
  have hx2 := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hy2 := pow_le_pow_left₀ (abs_nonneg _) hy 2
  have hd2 := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hx2 hy2 hd2
  nlinarith only [ha, hb, hx2, hy2, hd2, sq_nonneg (x-y), sq_nonneg (w-x-y-2*q*m),
    sq_nonneg (w-2*x-2*y)]

/-- The excess above a constant multiple of the variance scale. -/
theorem excess_le (E : Expectation Ω) {W X Y M : Ω → ℝ} {q : ℝ}
    (hW : Continuous W) (hX : Continuous X) (hY : Continuous Y) (hM : Continuous M)
    (hw : ∀ ω, |W ω| ≤ 1) (he : ∀ ω, |W ω-X ω-Y ω-q*M ω| ≤ d)
    (hm : E (fun ω => M ω ^ 2) ≤ p)
    (hr : 0 < r) (hC : 0 < C) (hL : 0 ≤ L)
    (hx : ∀ u, E (fun ω => Real.exp (u * X ω)) ≤ Real.exp (C*u^2/r))
    (hy : ∀ u, E (fun ω => Real.exp (u * Y ω)) ≤ Real.exp (C*u^2/r)) :
    E (fun ω => max (W ω^2 - L/r) 0) ≤
      4*d^2 + 4*q^2*p + 4*Real.exp (-(L/(32*C))) := by
  let t := √(L/r/8)
  let z := t*r/(2*C)
  have ht : 8*t^2 = L/r := by
    unfold t
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hz : 0 ≤ z := by unfold z t; positivity
  have ha := continuous_guard t z hX
  have hb := continuous_guard t z hY
  have hc : Continuous (fun ω => 4*d^2 + 4*q^2*M ω^2) :=
    continuous_const.add ((hM.pow 2).const_mul _)
  have h₁ : E (fun ω => max (W ω^2 - L/r) 0) ≤
      E (fun ω => 4*d^2 + 4*q^2*M ω^2 + (guardExp t z (X ω) + guardExp t z (Y ω))) := by
    refine E.mono (((hW.pow 2).sub continuous_const).max continuous_const)
      (hc.add (ha.add hb)) fun ω => ?_
    rw [← ht]
    exact excess_point (hw ω) (he ω) hz
  erw [E.add hc (ha.add hb), E.add ha hb,
    E.add continuous_const ((hM.pow 2).const_mul _), E.const, E.mul _ (hM.pow 2)] at h₁
  refine h₁.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hm (by positivity))) ?_)
  exact (add_le_add (guard_le E hX ht hr hC rfl hx) (guard_le E hY ht hr hC rfl hy)).trans_eq
    (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral
end
