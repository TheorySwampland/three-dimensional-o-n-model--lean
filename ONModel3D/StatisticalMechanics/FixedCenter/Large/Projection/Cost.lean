module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Band
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Algebra.Order.Ring.Pow

/-! The constants of the banded forms decay faster than any power of the
band width, center-kernel/projection.md, lines 180–196. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection

open MeasureTheory MvPolynomial LeeYang PhaseDiagram
open scoped InnerProductSpace

variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ+} {a b : Fin N} {φ ψ : Poly I N}

/-- A common bound for the action and its hidden derivatives. -/
def size (a b : Fin N) (S : Poly I N) : ℝ :=
  1 + ‖evC S‖ + ∑ i, (‖evC (pderiv (i, a) S)‖ + ‖evC (pderiv (i, b) S)‖)

omit [DecidableEq I] in
theorem one_le_size (a b : Fin N) (S : Poly I N) : 1 ≤ size a b S := by
  have h : 0 ≤ ∑ i, (‖evC (pderiv (i, a) S)‖ + ‖evC (pderiv (i, b) S)‖) :=
    Finset.sum_nonneg fun _ _ => by positivity
  unfold size
  linarith only [h, norm_nonneg (evC S)]

omit [DecidableEq I] in
theorem abs_ev_le_size (a b : Fin N) (S : Poly I N) (σ : I → Spin N) :
    |ev S σ| ≤ size a b S := by
  have h : 0 ≤ ∑ i, (‖evC (pderiv (i, a) S)‖ + ‖evC (pderiv (i, b) S)‖) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have := (evC S).norm_coe_le_norm σ
  rw [Real.norm_eq_abs, evC_apply] at this
  unfold size
  linarith only [h, this]

omit [DecidableEq I] in
theorem abs_ev_pderiv_le_size (a b : Fin N) (S : Poly I N) (i : I) (σ : I → Spin N) :
    |ev (pderiv (i, a) S) σ| ≤ size a b S ∧ |ev (pderiv (i, b) S) σ| ≤ size a b S := by
  have h := Finset.single_le_sum (f := fun i => ‖evC (pderiv (i, a) S)‖ + ‖evC (pderiv (i, b) S)‖)
    (fun _ _ => by positivity) (Finset.mem_univ i)
  have h1 := (evC (pderiv (i, a) S)).norm_coe_le_norm σ
  have h2 := (evC (pderiv (i, b) S)).norm_coe_le_norm σ
  rw [Real.norm_eq_abs, evC_apply] at h1 h2
  unfold size
  constructor <;> linarith only [h, h1, h2, norm_nonneg (evC S),
    norm_nonneg (evC (pderiv (i, a) S)), norm_nonneg (evC (pderiv (i, b) S))]

theorem abs_reduced_le (hab : a ≠ b) (i : I) (V S : Poly I N) {D : ℕ} (hD : 0 < D)
    (σ : I → Spin N) :
    |ev (X (i, b) * V * (S ^ (D - 1) * rot a b (Pi.single i 1) S)) σ| ≤
      2 * size a b S ^ D * (((σ i).val a ^ 2 + (σ i).val b ^ 2) * |ev V σ|) := by
  have h0 := zero_le_one.trans (one_le_size a b S)
  obtain ⟨h1, h2⟩ := abs_ev_pderiv_le_size a b S i σ
  have hr : |ev (rot a b (Pi.single i 1) S) σ| ≤
      size a b S * (|(σ i).val a| + |(σ i).val b|) := by
    rw [rot_single hab, ev_sub, ev_mul, ev_mul, ev_X, ev_X]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith only [mul_le_mul_of_nonneg_left h2 (abs_nonneg ((σ i).val a)),
      mul_le_mul_of_nonneg_left h1 (abs_nonneg ((σ i).val b))]
  have hp : |ev S σ| ^ (D - 1) ≤ size a b S ^ (D - 1) :=
    pow_le_pow_left₀ (abs_nonneg _) (abs_ev_le_size a b S σ) _
  have hm : |(σ i).val b| * (|(σ i).val a| + |(σ i).val b|) ≤
      2 * ((σ i).val a ^ 2 + (σ i).val b ^ 2) := by
    rw [← sq_abs ((σ i).val a), ← sq_abs ((σ i).val b)]
    nlinarith only [sq_nonneg (|(σ i).val a| - |(σ i).val b|), sq_nonneg |(σ i).val a|,
      sq_nonneg |(σ i).val b|]
  simp only [ev_mul, ev_pow, ev_X, abs_mul, abs_pow]
  calc |(σ i).val b| * |ev V σ| * (|ev S σ| ^ (D - 1) * |ev (rot a b (Pi.single i 1) S) σ|)
      ≤ |(σ i).val b| * |ev V σ| * (size a b S ^ (D - 1) *
          (size a b S * (|(σ i).val a| + |(σ i).val b|))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hp hr (abs_nonneg _) (pow_nonneg h0 _))
          (by positivity)
    _ = size a b S ^ (D - 1 + 1) * |ev V σ| *
          (|(σ i).val b| * (|(σ i).val a| + |(σ i).val b|)) := by ring
    _ ≤ size a b S ^ (D - 1 + 1) * |ev V σ| * (2 * ((σ i).val a ^ 2 + (σ i).val b ^ 2)) :=
        mul_le_mul_of_nonneg_left hm (mul_nonneg (pow_nonneg h0 _) (abs_nonneg _))
    _ = _ := by
        rw [Nat.sub_add_cancel hD]
        ring

/-- The constants of the bands. -/
def bandCost (a b : Fin N) (S : Poly I N) (D : ℕ) : ℝ :=
  4 * Fintype.card I * N * (D * size a b S ^ D / D.factorial)

omit [DecidableEq I] in
theorem bandCost_nonneg (a b : Fin N) (S : Poly I N) (D : ℕ) : 0 ≤ bandCost a b S D := by
  have h0 := zero_le_one.trans (one_le_size a b S)
  unfold bandCost
  positivity

theorem abs_band_le (hab : a ≠ b) (S : Poly I N) (D : ℕ) {n m : ℕ} (hφ : φ ∈ visible I a b)
    (hψ : ψ ∈ visible I a b) (hn : φ.totalDegree ≤ n) (hm : ψ.totalDegree ≤ m) :
    |band a b S D φ ψ| ≤ bandCost a b S D * (n * m) * (‖read φ‖ * ‖read ψ‖) := by
  have h0 := zero_le_one.trans (one_le_size a b S)
  let Q : ℝ := (n * m) * (‖read φ‖ * ‖read ψ‖)
  have hQ : 0 ≤ Q := by positivity
  have ht (i : I) (k : Fin N) (hk : k ∈ outside a b) :
      |∫ σ, ev (X (i, a) * (pderiv (i, k) φ * pderiv (i, k) ψ) * S ^ D) σ ∂prior I N| ≤
        4 * (D * size a b S ^ D) * Q := by
    rw [band_term hab i (mul_mem (visible_pderiv hφ _) (visible_pderiv hψ _)), abs_neg, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) D)]
    rcases Nat.eq_zero_or_pos D with hD | hD
    · subst hD
      simp only [Nat.cast_zero, zero_mul, mul_zero, le_refl]
    have hc : Continuous fun σ : I → Spin N => ((σ i).val a ^ 2 + (σ i).val b ^ 2) *
        |ev (pderiv (i, k) φ * pderiv (i, k) ψ) σ| :=
      ((((continuous_ev (X (i, a))).pow 2).add ((continuous_ev (X (i, b))).pow 2)).congr
        fun σ => by simp).mul (continuous_ev _).abs
    have hb := (abs_integral_le_integral_abs (f := ev (X (i, b) * (pderiv (i, k) φ *
      pderiv (i, k) ψ) * (S ^ (D - 1) * rot a b (Pi.single i 1) S))) (μ := prior I N)).trans
        (integral_mono (integrable_ev _).abs
          ((hc.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _)
          (abs_reduced_le hab i _ S hD))
    rw [integral_const_mul] at hb
    have hr := integral_radius_le (mem_outside.mp hk) i hφ hψ hn hm
    simp only [ev_mul, abs_mul] at hb hr ⊢
    calc (D : ℝ) * _ ≤ D * (2 * size a b S ^ D * (2 * Q)) :=
          mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hr (by positivity)))
            (Nat.cast_nonneg D)
      _ = _ := by ring
  have hf : (0 : ℝ) < D.factorial := Nat.cast_pos.mpr D.factorial_pos
  rw [band, abs_mul, abs_of_nonneg (inv_nonneg.mpr hf.le)]
  have hs : |∑ i, ∑ k ∈ outside a b,
      ∫ σ, ev (X (i, a) * (pderiv (i, k) φ * pderiv (i, k) ψ) * S ^ D) σ ∂prior I N| ≤
        Fintype.card I * (N * (4 * (D * size a b S ^ D) * Q)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _
      ((N : ℝ) * (4 * (D * size a b S ^ D) * Q)) fun i _ => ?_).trans_eq (by simp))
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ (ht i)).trans ?_)
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := Finset.card_le_univ (outside a b)
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  refine (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hf.le)).trans_eq ?_
  unfold bandCost Q
  field_simp

omit [DecidableEq I] in
theorem summable_bandCost (a b : Fin N) (S : Poly I N) (d : ℕ) :
    Summable fun D => bandCost a b S D * (1 + ((D * d : ℕ) : ℝ)) ^ 5 := by
  have h0 := zero_le_one.trans (one_le_size a b S)
  let x : ℝ := 2 * size a b S * (1 + d) ^ 5
  have hs := (Real.summable_pow_div_factorial x).mul_left (4 * Fintype.card I * N : ℝ)
  refine hs.of_nonneg_of_le (fun D => mul_nonneg (bandCost_nonneg a b S D) (by positivity))
    fun D => ?_
  have h1 : (1 + ((D * d : ℕ) : ℝ)) ^ 5 ≤ ((1 + (d : ℝ)) ^ 5) ^ D := by
    rw [← pow_mul, mul_comm 5 D, pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ 5
    rw [Nat.cast_mul]
    exact one_add_mul_le_pow (by linarith only [Nat.cast_nonneg (α := ℝ) d]) D
  have h2 : (D : ℝ) ≤ 2 ^ D := by exact_mod_cast D.lt_two_pow_self.le
  have hf : (0 : ℝ) < D.factorial := Nat.cast_pos.mpr D.factorial_pos
  unfold bandCost x
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hf.le
  rw [mul_pow, mul_pow]
  exact mul_le_mul (mul_le_mul_of_nonneg_right h2 (pow_nonneg h0 _)) h1 (by positivity)
    (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection
end
