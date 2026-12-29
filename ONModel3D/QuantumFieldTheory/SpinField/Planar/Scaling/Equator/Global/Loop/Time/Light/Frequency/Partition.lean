module

public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Moving a polynomial across high spectral rows -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency

open Matrix
open scoped Matrix.Norms.L2Operator

variable {I : Type*} [DecidableEq I]

def partitionMatrix (a : I → ℝ) (P : ℂ → ℂ) (M : Matrix I I ℂ) (L : ℕ)
    (S : Finset I) (y : ℝ) : Matrix I I ℂ :=
  Matrix.of fun i j => if i ∈ S then
    (a i : ℂ)^L * M i j * (P (↑(a j / a i) : ℂ) - P (↑(a j / y) : ℂ)) else 0

private theorem partition_split [Fintype I] (a : I → ℝ) (P : ℂ → ℂ) (M : Matrix I I ℂ)
    (L : ℕ) {S : Finset I} {i₀ : I} (hi₀ : i₀ ∈ S) (y : ℝ) :
    partitionMatrix a P M L S y = partitionMatrix a P M L (S.erase i₀) (a i₀) +
      diagonal (fun i => if i ∈ S then (a i : ℂ)^L else 0) * M *
        diagonal (fun j => P (↑(a j / a i₀) : ℂ) - P (↑(a j / y) : ℂ)) := by
  ext i j
  rw [Matrix.add_apply, mul_diagonal, diagonal_mul]
  simp only [partitionMatrix, Matrix.of_apply]
  by_cases hi : i ∈ S
  · by_cases hh : i = i₀
    · subst i
      simp [hi₀]
    · have he : i ∈ S.erase i₀ := Finset.mem_erase.mpr ⟨hh, hi⟩
      simp only [ite_eq_left hi, ite_eq_left he]
      ring
  · have he : i ∉ S.erase i₀ := fun h => hi (Finset.mem_of_mem_erase h)
    simp [hi, he]

private theorem shift_bound (P : ℂ → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hP : ∀ x ∈ Set.Icc (0 : ℝ) (4/3), ∀ z ∈ Set.Icc (0 : ℝ) (4/3),
      ‖P (x : ℂ) - P (z : ℂ)‖ ≤ K * |x - z|)
    {x m y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hm : 3/4 ≤ m) (hmy : m ≤ y) :
    ‖P (↑(x / m) : ℂ) - P (↑(x / y) : ℂ)‖ ≤ 2 * K * (y - m) := by
  have hm' : 0 < m := (by norm_num : (0 : ℝ) < 3/4).trans_le hm
  have hy' : 0 < y := hm'.trans_le hmy
  have hwindow {t : ℝ} (ht : 3/4 ≤ t) : x / t ∈ Set.Icc (0 : ℝ) (4/3) := by
    have ht' : 0 < t := (by norm_num : (0 : ℝ) < 3/4).trans_le ht
    exact ⟨div_nonneg hx.1 ht'.le, (div_le_iff₀ ht').2 (by linarith only [hx.2, ht])⟩
  have hdiff : 0 ≤ x / m - x / y := sub_nonneg.mpr (div_le_div_of_nonneg_left hx.1 hm' hmy)
  have he : x / m - x / y = (x / (m * y)) * (y - m) := by
    field_simp [hm'.ne', hy'.ne']
  have hfactor : x / (m * y) ≤ 2 := by
    apply (div_le_iff₀ (mul_pos hm' hy')).2
    have hd : (3/4 : ℝ) * (3/4) ≤ m * y :=
      mul_le_mul hm (hm.trans hmy) (by norm_num) hm'.le
    linarith only [hx.2, hd]
  calc
    _ ≤ K * |x / m - x / y| := hP _ (hwindow hm) _ (hwindow (hm.trans hmy))
    _ = K * ((x / (m * y)) * (y - m)) := by rw [abs_of_nonneg hdiff, he]
    _ ≤ K * (2 * (y - m)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfactor (sub_nonneg.mpr hmy)) hK
    _ = _ := by ring

private theorem power_gap {m y : ℝ} (hm : 0 ≤ m) (hmy : m ≤ y) (L : ℕ) :
    ((L : ℝ) + 1) * (y - m) * m^L ≤ y^(L + 1) - m^(L + 1) := by
  have hterm (k : ℕ) (hk : k ∈ Finset.range (L + 1)) : m^L ≤ y^k * m^(L + 1 - 1 - k) := by
    have hk' : k ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    calc
      m^L = m^k * m^(L + 1 - 1 - k) := by
        rw [← pow_add, show k + (L + 1 - 1 - k) = L by omega]
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm hmy k) (pow_nonneg hm _)
  calc
    _ = (∑ _ ∈ Finset.range (L + 1), m^L) * (y - m) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring
    _ ≤ (∑ k ∈ Finset.range (L + 1), y^k * m^(L + 1 - 1 - k)) * (y - m) :=
      mul_le_mul_of_nonneg_right (Finset.sum_le_sum hterm) (sub_nonneg.mpr hmy)
    _ = _ := geom_sum₂_mul y m (L + 1)

theorem partition_bound [Fintype I] (a : I → ℝ) (ha : ∀ i, a i ∈ Set.Icc 0 1)
    (P : ℂ → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hP : ∀ x ∈ Set.Icc (0 : ℝ) (4/3), ∀ z ∈ Set.Icc (0 : ℝ) (4/3),
      ‖P (x : ℂ) - P (z : ℂ)‖ ≤ K * |x - z|)
    (M : Matrix I I ℂ) (L : ℕ) (S : Finset I) {y : ℝ} (hy : 0 ≤ y)
    (hS : ∀ i ∈ S, 3/4 ≤ a i ∧ a i ≤ y) :
    ‖partitionMatrix a P M L S y‖ ≤ 2 * K * ‖M‖ * (y^(L + 1) / ((L : ℝ) + 1)) := by
  suffices h : ∀ (T : Finset I) (v : ℝ), 0 ≤ v → (∀ i ∈ T, 3/4 ≤ a i ∧ a i ≤ v) →
      ‖partitionMatrix a P M L T v‖ ≤ 2 * K * ‖M‖ * (v^(L + 1) / ((L : ℝ) + 1)) from h S y hy hS
  intro T
  refine Finset.strongInductionOn T ?_
  intro S ih y hy hS
  by_cases hS' : S.Nonempty
  · obtain ⟨i₀, hi₀, hmax⟩ := S.exists_max_image a hS'
    let m := a i₀
    have hm0 : 0 ≤ m := (ha i₀).1
    have hmy : m ≤ y := (hS i₀ hi₀).2
    have hrec := ih (S.erase i₀) (Finset.erase_ssubset hi₀) m hm0
      (fun i hi => ⟨(hS i (Finset.mem_of_mem_erase hi)).1, hmax i (Finset.mem_of_mem_erase hi)⟩)
    let D := diagonal (fun i => if i ∈ S then (a i : ℂ)^L else 0)
    let Q := diagonal (fun j => P (↑(a j / m) : ℂ) - P (↑(a j / y) : ℂ))
    have hD : ‖D‖ ≤ m^L := by
      dsimp only [D]
      rw [l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg (pow_nonneg hm0 _)).2 fun i => ?_
      by_cases hi : i ∈ S
      · rw [ite_eq_left hi, norm_pow, Complex.norm_of_nonneg (ha i).1]
        exact pow_le_pow_left₀ (ha i).1 (hmax i hi) _
      · rw [ite_eq_right hi, norm_zero]
        exact pow_nonneg hm0 _
    have hQ : ‖Q‖ ≤ 2 * K * (y - m) := by
      dsimp only [Q]
      rw [l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg zero_le_two hK) (sub_nonneg.mpr hmy))).2
        fun i => shift_bound P hK hP (ha i) (hS i₀ hi₀).1 hmy
    have hprod : ‖D * M * Q‖ ≤ m^L * ‖M‖ * (2 * K * (y - m)) :=
      norm_mul_le_of_le (norm_mul_le_of_le hD le_rfl) hQ
    have hgap : (y - m) * m^L ≤ (y^(L + 1) - m^(L + 1)) / ((L : ℝ) + 1) := by
      apply (le_div_iff₀ (by positivity)).2
      calc
        _ = ((L : ℝ) + 1) * (y - m) * m^L := by ring
        _ ≤ _ := power_gap hm0 hmy L
    rw [partition_split a P M L hi₀ y]
    change ‖partitionMatrix a P M L (S.erase i₀) m + D * M * Q‖ ≤ _
    calc
      _ ≤ ‖partitionMatrix a P M L (S.erase i₀) m‖ + ‖D * M * Q‖ := norm_add_le _ _
      _ ≤ 2 * K * ‖M‖ * (m^(L + 1) / ((L : ℝ) + 1)) + m^L * ‖M‖ * (2 * K * (y - m)) :=
        add_le_add hrec hprod
      _ = 2 * K * ‖M‖ * (m^(L + 1) / ((L : ℝ) + 1)) + 2 * K * ‖M‖ * ((y - m) * m^L) := by ring
      _ ≤ 2 * K * ‖M‖ * (m^(L + 1) / ((L : ℝ) + 1)) +
          2 * K * ‖M‖ * ((y^(L + 1) - m^(L + 1)) / ((L : ℝ) + 1)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hgap (by positivity))
      _ = _ := by ring
  · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS'
    subst S
    rw [show partitionMatrix a P M L ∅ y = 0 by ext i j; simp [partitionMatrix], norm_zero]
    positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency
end
