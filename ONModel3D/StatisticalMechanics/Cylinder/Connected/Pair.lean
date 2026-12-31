module

public import ONModel3D.StatisticalMechanics.Cylinder.Connected.Power
public import ONModel3D.StatisticalMechanics.Cylinder.Infrared.Definition
import Mathlib.Tactic

/-! Recovering the unweighted pairing. Interpolation of the multiplier loss
against the unit bound costs half a power of frequency, which is summable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Connected

open Shape Real

variable {N L : ℕ+} {r n : ℕ} [NeZero r] {D x w q : ℝ} {k : Frequency}

def loss (D : ℝ) := 2 * √(12 * π) * D^2

def mass (N : ℕ+) := (N.val:ℝ) * ∑' k, majorant k

theorem mass_nonneg (N : ℕ+) : 0 ≤ mass N :=
  mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg majorant_nonneg)

theorem loss_nonneg (D : ℝ) : 0 ≤ loss D := by
  unfold loss
  positivity

private theorem sum_dominate {a : ℝ} (ha : 0 ≤ a) {f : Fin N → Box L r → ℝ}
    (h : ∀ i p, f i p ≤ a * majorant (represent L r p)) :
    (∑ i, ∑ p, f i p) ≤ mass N * a := by
  have hs := tsum_comp_le_tsum_of_inj summable_majorant majorant_nonneg
    (represent_injective L r)
  rw [tsum_fintype] at hs
  have hh (i : Fin N) : (∑ p, f i p) ≤ a * ∑' k, majorant k := by
    refine (Finset.sum_le_sum (fun p _ => h i p)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hs ha
  refine (Finset.sum_le_sum (fun i _ => hh i)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mass]
  ring

private theorem fade (hx : 1 ≤ x) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (he : 1-w ≤ 12 * π * x^90 * height k / x^100) :
    1-w^2 ≤ 2 * √(12 * π) * √(height k) / x^5 := by
  have hx' := zero_lt_one.trans_le hx
  have hh := height_pos k
  have hl : 1-w ≤ √(12 * π) * √(height k) / x^5 := by
    refine (pow_le_pow_iff_left₀ (sub_nonneg.mpr hw') (by positivity) (by decide : 2 ≠ 0)).mp ?_
    refine (show (1-w)^2 ≤ 1-w by nlinarith only [mul_nonneg hw (sub_nonneg.mpr hw')]).trans
      (he.trans_eq ?_)
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hh.le]
    field_simp
  rw [mul_assoc 2, mul_div_assoc 2]
  linarith only [hl, sq_nonneg (1-w)]

private theorem square_le_of (hq : |q| ≤ D / height k ^ 2) :
    q^2 ≤ D^2 * majorant k := by
  have h := pow_le_pow_left₀ (abs_nonneg q) hq 2
  rw [sq_abs, div_pow, ← pow_mul, show 2 * 2 = 4 by decide] at h
  refine h.trans ?_
  rw [majorant, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_sqrt.mpr (height_ge k))) (by positivity)

private theorem square_le (hq : |q| ≤ D * x^201 / height k ^ 2) :
    q^2 ≤ D^2 * x^402 * majorant k :=
  (square_le_of hq).trans_eq (by ring)

open Filter
open Excess (lower upper)

theorem pairing_bound {β ρ m δ : ℝ} (hi : Rough N β ρ m r δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L in widths, ∀ t ∈ Set.Icc (lower δ L) (2 * upper δ L),
      pairing N L β ρ m r t ≤ C * upper δ L ^ 2 := by
  obtain ⟨C,hC,hh⟩ := hi
  have hm := mass_nonneg N
  refine ⟨1 + mass N * C^2 / 2,by positivity,?_⟩
  filter_upwards [hh] with L hL t ht
  have h := sum_dominate (f := fun i p =>
    scaledSpectrum N L β ρ m r t i (represent L r p) ^ 2)
    (sq_nonneg (C * upper δ L)) (fun i p => square_le_of (hL t ht i _ (fundamental_represent p)))
  rw [pairing]
  linarith only [h, sq_nonneg (upper δ L)]

private theorem square_loss (hx : 1 ≤ x) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (he : 1-w ≤ 12 * π * x^90 * height k / x^100)
    (hq : |q| ≤ D * x^201 / height k ^ 2) :
    (1-w^2) * q^2 ≤ loss D * x^399 * majorant k := by
  have hx' := zero_lt_one.trans_le hx
  have hh := height_pos k
  have hs := pow_le_pow_left₀ (abs_nonneg q) hq 2
  rw [sq_abs] at hs
  calc
    _ ≤ (2 * √(12 * π) * √(height k) / x^5) * (D * x^201 / height k ^ 2)^2 :=
      mul_le_mul (fade hx hw hw' he) hs (sq_nonneg _) (by positivity)
    _ = loss D * x^397 * majorant k := by
      rw [loss, majorant]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide)) (loss_nonneg D))
      (majorant_nonneg k)

private theorem majorant_le_one (k : Frequency) : majorant k ≤ 1 := by
  have hh := height_pos k
  rw [majorant, div_le_iff₀ (by positivity), one_mul]
  exact Real.sqrt_le_iff.mpr ⟨by positivity,by
    rw [← pow_mul]
    exact le_self_pow₀ (height_ge k) (by decide)⟩

theorem pair_bound (hn : (n:ℝ) ≤ (L.val:ℝ) ^ (9/10:ℝ))
    (W : Box L r → ℝ) (Q : Fin N → Box L r → ℝ)
    (hw : ∀ p, 0 ≤ W p) (hw' : ∀ p, W p ≤ 1)
    (he : ∀ p, 1 - W p ≤ 12 * π * n * height (represent L r p) / L.val)
    (hq : ∀ i p, |Q i p| ≤ D * hundredth L ^ 201 / height (represent L r p) ^ 2) :
    (∑ i, ∑ p, W p ^ 2 * Q i p ^ 2) ≤ mass N * D^2 * hundredth L ^ 402 ∧
    |(∑ i, ∑ p, W p ^ 2 * Q i p ^ 2) - ∑ i, ∑ p, Q i p ^ 2| ≤
      mass N * loss D * hundredth L ^ 399 ∧
    ∀ i p, Q i p ^ 2 ≤ D^2 * hundredth L ^ 402 ∧
      |W p * Q i p ^ 2 - Q i p ^ 2| ≤ loss D * hundredth L ^ 399 := by
  have hx := hundredth_ge L
  have hx' := hundredth_pos L
  have hm (p : Box L r) : W p ^ 2 ≤ W p := by
    rw [sq]
    exact mul_le_of_le_one_right (hw p) (hw' p)
  have hh (i : Fin N) (p : Box L r) :
      (1 - W p ^ 2) * Q i p ^ 2 ≤ loss D * hundredth L ^ 399 * majorant (represent L r p) := by
    apply square_loss hx (hw p) (hw' p) _ (hq i p)
    rw [block_size] at hn
    rw [hundredth_pow]
    exact (he p).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by positivity))
        (height_pos _).le) (by positivity))
  have hd := mul_nonneg (loss_nonneg D) (pow_nonneg hx'.le 399)
  refine ⟨?_,?_,?_⟩
  · rw [mul_assoc (mass N)]
    refine sum_dominate (by positivity) fun i p => ?_
    exact (mul_le_of_le_one_left (sq_nonneg _) ((hm p).trans (hw' p))).trans
      (square_le (hq i p))
  · rw [abs_sub_comm, ← Finset.sum_sub_distrib, mul_assoc (mass N)]
    simp_rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)).trans ?_
    refine sum_dominate hd fun i p => ?_
    rw [← one_sub_mul, abs_of_nonneg (mul_nonneg
      (sub_nonneg.mpr ((hm p).trans (hw' p))) (sq_nonneg _))]
    exact hh i p
  · intro i p
    refine ⟨(square_le (hq i p)).trans (mul_le_of_le_one_right (by positivity)
      (majorant_le_one _)),?_⟩
    rw [abs_sub_comm, ← one_sub_mul, abs_of_nonneg
      (mul_nonneg (sub_nonneg.mpr (hw' p)) (sq_nonneg _))]
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left (hm p) _) (sq_nonneg _)).trans
      ((hh i p).trans (mul_le_of_le_one_right hd (majorant_le_one _)))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Connected
end
