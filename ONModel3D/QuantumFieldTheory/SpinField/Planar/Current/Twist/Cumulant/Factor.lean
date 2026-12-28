module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation.Residue

/-! Along an imaginary line through a Lee–Yang polynomial, each real
root contributes a complex number whose squared norm is its real part.
Its second and fourth powers are therefore bounded by that same real
part. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Cumulant

open Polynomial
open Complex (I)
open NonGaussian.LeeYang.Truncation (read sub_ne)

def jet (p : ℝ[X]) (n : ℕ) : ℂ :=
  I ^ n * read (derivative^[n] p) I / read p I

/-- All moments are normalized at the selected field. -/
def second (m : ℕ → ℂ) : ℂ := m 2 - m 1 ^ 2

def fourth (m : ℕ → ℂ) : ℂ :=
  m 4 - 4 * m 1 * m 3 - 3 * m 2 ^ 2 + 12 * m 1 ^ 2 * m 2 - 6 * m 1 ^ 4

variable {p : ℝ[X]}

theorem factor (a : ℝ) (hp : read p I ≠ 0) (n : ℕ) :
    jet (p * (X - C a)) (n+1) =
      jet p (n+1) + (n+1 : ℂ) * (I / (I - a)) * jet p n := by
  have hd : derivative^[n+1] (p * (X - C a)) =
      derivative^[n+1] p * (X - C a) + (n+1) • derivative^[n] p := by
    rw [mul_sub,mul_comm p (C a),iterate_derivative_sub,iterate_derivative_mul_X,
      iterate_derivative_C_mul,Nat.add_sub_cancel,mul_sub]
    ring
  have ha : I - (a:ℂ) ≠ 0 := sub_ne (by simp) a
  have he : read (X - C a) I = I - a := by simp [NonGaussian.LeeYang.Truncation.read]
  unfold jet
  rw [hd]
  simp only [NonGaussian.LeeYang.Truncation.read,map_add,map_mul,map_nsmul]
  simp only [nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  unfold NonGaussian.LeeYang.Truncation.read at he hp
  rw [he,pow_succ]
  field_simp

theorem increments (a : ℝ) (hp : read p I ≠ 0) :
    let y := I / (I - a)
    let q := p * (X - C a)
    jet q 1 = jet p 1 + y ∧
    second (jet q) = second (jet p) - y ^ 2 ∧
    fourth (jet q) = fourth (jet p) - 6 * y ^ 4 := by
  have h0 : jet p 0 = 1 := by simp only [jet,pow_zero,Function.iterate_zero_apply,one_mul,div_self hp]
  have h1 := factor a hp 0
  have h2 := factor a hp 1
  have h3 := factor a hp 2
  have h4 := factor a hp 3
  norm_num [h0] at h1 h2 h3 h4
  dsimp only [second,fourth]
  rw [h4,h3,h2,h1]
  exact ⟨rfl,by ring,by ring⟩

theorem factor_bound (a : ℝ) :
    let y := I / (I - a)
    (-(y^2).re) - (y^4).re ≤ 2 * y.re := by
  intro y
  have he : ‖y‖ ^ 2 = y.re := by
    rw [show y = I / (I-a) from rfl,norm_div,div_pow,Complex.norm_I,one_pow,
      ← Complex.normSq_eq_norm_sq,Complex.div_re]
    simp
  have hy : y.re ≤ 1 := by nlinarith [(abs_le.mp (Complex.abs_re_le_norm y)).2]
  have h4 : ‖y^4‖ ≤ y.re := by
    rw [norm_pow,show (4:ℕ) = 2*2 by decide,pow_mul,he,sq]
    exact mul_le_of_le_one_right ((sq_nonneg _).trans_eq he) hy
  have h2 : ‖y^2‖ = y.re := by rw [norm_pow,he]
  linarith only [h2,h4,(abs_le.mp (Complex.abs_re_le_norm (y^2))).1,
    (abs_le.mp (Complex.abs_re_le_norm (y^4))).1]

theorem polynomial (hs : p.Splits) (hp : read p I ≠ 0) :
    (second (jet p)).re + (fourth (jet p)).re / 6 ≤ 2 * (jet p 1).re := by
  suffices H : ∀ s : Multiset ℝ, ∀ c : ℝ, ∀ q : ℝ[X],
      q = C c * (s.map (X - C ·)).prod → read q I ≠ 0 →
      (second (jet q)).re + (fourth (jet q)).re / 6 ≤ 2 * (jet q 1).re from
    H p.roots p.leadingCoeff p hs.eq_prod_roots hp
  intro s c q he hn
  subst q
  induction s using Multiset.induction_on with
  | empty =>
    simp [second,fourth,jet,NonGaussian.LeeYang.Truncation.read,Function.iterate_succ_apply']
  | @cons a s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,mul_comm (X - C a),← mul_assoc] at hn ⊢
    have hm : read (C c * (s.map (X - C ·)).prod) I ≠ 0 := by
      rw [NonGaussian.LeeYang.Truncation.read,map_mul] at hn
      exact left_ne_zero_of_mul hn
    obtain ⟨h1,h2,h4⟩ := increments a hm
    rw [h1,h2,h4,Complex.add_re,Complex.sub_re,Complex.sub_re]
    have hk (z : ℂ) : ((6:ℂ) * z).re = 6 * z.re := by simp [Complex.mul_re]
    rw [hk]
    have ha := factor_bound a
    dsimp only at ha
    linarith only [ih hm,ha]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Cumulant
end
