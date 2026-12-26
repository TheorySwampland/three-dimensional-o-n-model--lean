module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope.Polynomial
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope.Truncation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Subtract the value of the ratio at zero before approximating its numerator.
Markov's inequality turns a bound for oscillation into one for the derivative.
Using a sufficiently thin boundary strip in the preceding oscillation bound
allows its derivative term to be absorbed, centerstep/slope.md (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope

open Set

local notation "U" => Set.Icc (0 : ℝ) 1

/-- Polynomial approximations of the denominator and of the numerator F·D,
together with uniform denominator bounds. -/
def QuotientBound (K : ℕ) (B ε : ℝ) (F F' : ℝ → ℝ) : Prop :=
  ∃ D D' : ℝ → ℝ,
    (∀ x ∈ U, 1 ≤ D x ∧ D x ≤ B ∧ |D' x| ≤ B) ∧
    Approx K ε D D' ∧ Approx K ε (fun x => F x * D x) (fun x => F' x * D x + F x * D' x)

variable {F F' R R' : ℝ → ℝ} {K : ℕ} {B ε H : ℝ}

theorem QuotientBound.derivative (h : QuotientBound K B ε F F') (hB : 1 ≤ B)
    (he : 0 < ε) (h0 : |F 0| ≤ 1) {M : ℝ} (hM : 0 ≤ M) (hm : ∀ x ∈ U, |F x - F 0| ≤ M)
    {x : ℝ} (hx : x ∈ U) : |F' x| ≤ 8 * (1 + (K : ℝ)) ^ 2 * B * (M + ε) := by
  obtain ⟨D,D',hd,hdp,hap⟩ := h
  have hb : 0 < B := lt_of_lt_of_le one_pos hB
  have ha := hap.sub (hdp.scale (F 0))
  have ha' := ha.mono le_rfl (show ε + |F 0| * ε ≤ 2*ε by
    linarith only [mul_le_of_le_one_left he.le h0])
  have hv := ha'.deriv_bound (B := M * B) (by positivity) (fun y hy => by
    rw [← sub_mul, abs_mul, abs_of_pos (one_pos.trans_le (hd y hy).1)]
    exact mul_le_mul (hm y hy) (hd y hy).2.1 (zero_le_one.trans (hd y hy).1) hM) hx
  have h1 : |(F x - F 0) * D' x| ≤ M * B := by
    rw [abs_mul]
    exact mul_le_mul (hm x hx) (hd x hx).2.2 (abs_nonneg _) hM
  have h2 : |F' x| ≤ |F' x * D x| := by
    rw [abs_mul, abs_of_pos (one_pos.trans_le (hd x hx).1)]
    exact le_mul_of_one_le_right (abs_nonneg _) (hd x hx).1
  refine h2.trans ?_
  rw [show F' x * D x = (F' x * D x + F x * D' x - F 0 * D' x) -
    (F x - F 0) * D' x by ring]
  refine (abs_sub _ _).trans ((add_le_add hv h1).trans ?_)
  have h3 : M*B + 2*ε ≤ 2*B*(M+ε) := by
    linarith only [mul_nonneg hM hb.le, mul_le_mul_of_nonneg_right hB he.le]
  have h4 : 4 * (K : ℝ)^2 + 1 ≤ 4 * (1 + (K : ℝ))^2 := by
    linarith only [Nat.cast_nonneg (α := ℝ) K]
  linarith only [mul_le_mul h4 h3 (by positivity) (by positivity)]

theorem absorb {A S L : ℝ} (hA : 1 ≤ A) (hH : 0 ≤ H) (he : 0 ≤ ε)
    (h : L ≤ A * (2 * (1 / (4*A)) * L + S / (1 / (4*A)) ^ 2 + H + ε)) :
    L ≤ 32 * A ^ 3 * (S + H + ε) := by
  have hp : 0 < A := one_pos.trans_le hA
  have heq : A * (2 * (1 / (4*A)) * L + S / (1 / (4*A)) ^ 2 + H + ε) =
      L / 2 + 16 * A ^ 3 * S + A * (H + ε) := by field_simp; ring
  rw [heq] at h
  have h1 : A ≤ 16 * A^3 := by
    linarith only [mul_le_mul_of_nonneg_left (show 1 ≤ A^2 from one_le_pow₀ hA) hp.le, hp.le]
  linarith only [h, mul_le_mul_of_nonneg_right h1 (add_nonneg hH he)]

theorem Cut.derivative (h : Cut R R' F F' H) (hp : QuotientBound (K+K) B ε F F')
    (hB : 1 ≤ B) (he : 0 < ε) (h0 : |F 0| ≤ 1) {x : ℝ} (hx : x ∈ U) :
    |F' x| ≤ 1048576 * B ^ 3 * (1 + (K:ℝ)) ^ 6 * (area R' + H + ε) := by
  let A := 32 * (1 + (K:ℝ)) ^ 2 * B
  have hb : 0 < B := one_pos.trans_le hB
  have ha : 1 ≤ A := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)))) hB
  have hapos := one_pos.trans_le ha
  obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨x,hx⟩ h.low.slope.abs
  have hl (r : ℝ) (hr : r ∈ U) : |F' r| ≤ |F' z| := hm hr
  have hd : 0 < 1 / (4*A) := by positivity
  have hd' : 2 * (1 / (4*A)) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  have hu {y : ℝ} (hy : y ∈ U) := h.oscillation hd hd' hl hy
  have hm0 := (abs_nonneg _).trans (hu (left_mem_Icc.mpr zero_le_one))
  have h1 := hp.derivative hB he h0 hm0 (fun _ hy => hu hy) hz
  have h2 : 8 * (1 + ((K+K:ℕ) : ℝ)) ^ 2 * B ≤ A := by
    rw [Nat.cast_add]
    exact mul_le_mul_of_nonneg_right (by linarith only [Nat.cast_nonneg (α := ℝ) K]) hb.le
  have h3 := h1.trans (mul_le_mul_of_nonneg_right h2 (add_nonneg hm0 he.le))
  refine (hl _ hx).trans ((absorb ha h.tail_nonneg he.le h3).trans_eq ?_)
  unfold A
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope
end
