module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Tactic

/-! The modulus of an exponential moment of a small complex variable,
uniform-phase-diagram/center/angle.md, lines 60–72. The second cumulant
enters with its exact coefficient and the remainder is cubic. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle

open MeasureTheory

private theorem exp_remainder {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖Complex.exp w - (1 + w + w^2 / 2)‖ ≤ ‖w‖^3 := by
  have h := Complex.exp_bound hw (n := 3) (by norm_num)
  have hs : (∑ m ∈ Finset.range 3, w^m / (m.factorial : ℂ)) = 1 + w + w^2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hs] at h
  refine h.trans (mul_le_of_le_one_right (by positivity) ?_)
  norm_num [Nat.factorial]

/-- The two moments multiplied by the inverse exponential of the second cumulant. -/
private theorem cancel_bound {a b z : ℂ} {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 4)
    (ha : ‖a‖ ≤ η) (hb : ‖b‖ ≤ η^2) (hz : ‖z - (1 + a + b / 2)‖ ≤ η^3) :
    ‖z‖ ≤ Real.exp ((a + (b - a^2) / 2).re + 40 * η^3) := by
  let c := a + (b - a^2) / 2
  have hq : ‖(b - a^2) / 2‖ ≤ η^2 := by
    rw [norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num)]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow]
    nlinarith [pow_le_pow_left₀ (norm_nonneg a) ha 2]
  have hη2 : η^2 ≤ η / 4 := by nlinarith
  have hc : ‖c‖ ≤ 2 * η := (norm_add_le _ _).trans (by linarith)
  have hc1 : ‖-c‖ ≤ 1 := by rw [norm_neg]; linarith
  have he := exp_remainder hc1
  rw [norm_neg] at he
  have hc3 : ‖c‖^3 ≤ 8 * η^3 := by
    calc ‖c‖^3 ≤ (2*η)^3 := pow_le_pow_left₀ (norm_nonneg _) hc 3
      _ = 8 * η^3 := by ring
  have hr : ‖Complex.exp (-c) - (1 - c + c^2 / 2)‖ ≤ 8 * η^3 := by
    have hs : (1 + -c + (-c)^2 / 2) = 1 - c + c^2 / 2 := by ring
    rw [hs] at he
    exact he.trans hc3
  have hx : ‖Complex.exp (-c)‖ ≤ 3 := by
    refine (Complex.norm_exp_le_exp_norm _).trans ?_
    rw [norm_neg]
    have : ‖c‖ ≤ 1 := by linarith
    exact (Real.exp_le_exp.mpr this).trans (by linarith [Real.exp_one_lt_three])
  have hp : ‖1 + a + b / 2‖ ≤ 2 := by
    have h2 : ‖b / 2‖ ≤ η^2 / 2 := by
      rw [norm_div, Complex.norm_ofNat]
      linarith
    calc ‖1 + a + b / 2‖ ≤ ‖(1:ℂ)‖ + ‖a‖ + ‖b/2‖ := norm_add₃_le
      _ ≤ 2 := by rw [norm_one]; nlinarith
  have hd : ‖(1 + a + b / 2) * (1 - c + c^2 / 2) - 1‖ ≤ 12 * η^3 := by
    let r := (b - a^2) / 2
    have hi : (1 + a + b / 2) * (1 - c + c^2 / 2) - 1 =
        c^3 / 2 - r * (2 * a + r) / 2 - a^2 * c / 2 + a^2 * c^2 / 4 := by
      simp only [c, r]
      ring
    have n1 : ‖c^3 / 2‖ ≤ 4 * η^3 := by
      rw [norm_div, Complex.norm_ofNat, norm_pow]
      linarith
    have n2 : ‖r * (2 * a + r) / 2‖ ≤ 2 * η^3 := by
      have hs : ‖2 * a + r‖ ≤ 3 * η := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_ofNat]
        have hr : ‖r‖ ≤ η^2 := hq
        linarith
      rw [norm_div, Complex.norm_ofNat, norm_mul]
      have := mul_le_mul hq hs (norm_nonneg _) (sq_nonneg η)
      have h3 : η^2 * (3 * η) = 3 * η^3 := by ring
      linarith [pow_nonneg h0 3]
    have ha2 : ‖a‖^2 ≤ η^2 := pow_le_pow_left₀ (norm_nonneg _) ha 2
    have n3 : ‖a^2 * c / 2‖ ≤ η^3 := by
      rw [norm_div, Complex.norm_ofNat, norm_mul, norm_pow]
      have := mul_le_mul ha2 hc (norm_nonneg _) (sq_nonneg η)
      have h3 : η^2 * (2 * η) = 2 * η^3 := by ring
      linarith
    have n4 : ‖a^2 * c^2 / 4‖ ≤ η^3 := by
      rw [norm_div, Complex.norm_ofNat, norm_mul, norm_pow, norm_pow]
      have hc2 := pow_le_pow_left₀ (norm_nonneg c) hc 2
      have := mul_le_mul ha2 hc2 (sq_nonneg _) (sq_nonneg η)
      have h3 : η^2 * (2 * η)^2 = 4 * (η * η^3) := by ring
      have h4 : η * η^3 ≤ 1 * η^3 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg h0 3)
      linarith
    rw [hi]
    refine (norm_add_le _ _).trans ?_
    have m1 := norm_sub_le (c^3 / 2 - r * (2 * a + r) / 2) (a^2 * c / 2)
    have m2 := norm_sub_le (c^3 / 2) (r * (2 * a + r) / 2)
    linarith [pow_nonneg h0 3]
  have hf : ‖z * Complex.exp (-c) - 1‖ ≤ 40 * η^3 := by
    have hi : z * Complex.exp (-c) - 1 = (z - (1 + a + b/2)) * Complex.exp (-c) +
        (1 + a + b/2) * (Complex.exp (-c) - (1 - c + c^2/2)) +
          ((1 + a + b/2) * (1 - c + c^2/2) - 1) := by ring
    rw [hi]
    refine (norm_add₃_le).trans ?_
    rw [norm_mul, norm_mul]
    have s1 := mul_le_mul hz hx (norm_nonneg _) (pow_nonneg h0 3)
    have s2 := mul_le_mul hp hr (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
    linarith [pow_nonneg h0 3]
  have hg : ‖z * Complex.exp (-c)‖ ≤ Real.exp (40 * η^3) := by
    have : z * Complex.exp (-c) = 1 + (z * Complex.exp (-c) - 1) := by ring
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]
    linarith [Real.add_one_le_exp (40 * η^3)]
  have hs : z = z * Complex.exp (-c) * Complex.exp c := by
    rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  rw [hs, norm_mul, Complex.norm_exp c, Real.exp_add, mul_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_right hg (Real.exp_pos _).le

variable {X : Type*} [MeasurableSpace X] {m : Measure X} [IsProbabilityMeasure m]

/-- The second cumulant bound for a complex variable of modulus at most `η`. -/
theorem norm_integral_exp_le {w : X → ℂ} (hw : AEStronglyMeasurable w m) {η : ℝ}
    (h0 : 0 ≤ η) (h1 : η ≤ 1 / 4) (hb : ∀ x, ‖w x‖ ≤ η) :
    ‖∫ x, Complex.exp (w x) ∂m‖ ≤
      Real.exp (((∫ x, w x ∂m) + ((∫ x, w x ^ 2 ∂m) - (∫ x, w x ∂m)^2) / 2).re + 40 * η^3) := by
  have hi {f : X → ℂ} (hf : AEStronglyMeasurable f m) {C : ℝ} (h : ∀ x, ‖f x‖ ≤ C) :
      Integrable f m := Integrable.of_bound hf C (ae_of_all _ h)
  have hb2 (x) : ‖w x ^ 2‖ ≤ η^2 := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb x) 2
  have i1 := hi hw hb
  have i2 := hi (hw.pow 2) hb2
  have i3 : Integrable (fun x => Complex.exp (w x)) m :=
    hi (Complex.continuous_exp.comp_aestronglyMeasurable hw) (C := Real.exp η) fun x =>
      (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (hb x))
  have hc {f : X → ℂ} {C : ℝ} (h : ∀ x, ‖f x‖ ≤ C) : ‖∫ x, f x ∂m‖ ≤ C := by
    simpa using norm_integral_le_of_norm_le_const (μ := m) (ae_of_all _ h)
  refine cancel_bound h0 h1 (hc hb) (hc hb2) ?_
  have he : (∫ x, Complex.exp (w x) ∂m) - (1 + (∫ x, w x ∂m) + (∫ x, w x ^ 2 ∂m) / 2) =
      ∫ x, Complex.exp (w x) - (1 + w x + w x ^ 2 / 2) ∂m := by
    have j0 : Integrable (fun _ : X => (1:ℂ)) m := integrable_const _
    have j2 : Integrable (fun x => w x ^ 2 / 2) m := i2.div_const 2
    have j1 : Integrable (fun x => 1 + w x) m := j0.add i1
    have j3 : Integrable (fun x => 1 + w x + w x ^ 2 / 2) m := j1.add j2
    rw [integral_sub i3 j3, integral_add j1 j2, integral_add j0 i1, integral_div]
    simp
  rw [he]
  exact hc fun x => (exp_remainder ((hb x).trans (by linarith))).trans
    (pow_le_pow_left₀ (norm_nonneg _) (hb x) 3)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle
end
