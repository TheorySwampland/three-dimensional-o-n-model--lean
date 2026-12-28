module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Gap

/-! The progress variable for close clusters is the product of all
pair distances truncated at one. We count ordered pairs, taking a unit
factor on the diagonal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Geometry

open Finset
open scoped Classical

variable {J X : Type} [PseudoMetricSpace X] {x y : J → X}
    {A : Finset J} {S b D : ℝ}

def truncated (x : J → X) (p : J × J) : ℝ :=
  if p.1 = p.2 then 1 else min 1 (dist (x p.1) (x p.2))

theorem truncated_nonneg (x : J → X) (p : J × J) : 0 ≤ truncated x p := by
  unfold truncated
  split
  · exact zero_le_one
  · exact le_min zero_le_one dist_nonneg

/-- A dyadic enlargement moves only the chosen cluster. -/
structure Expanded (x y : J → X) (A : Finset J) (S b : ℝ) : Prop where
  fixed : ∀ i ∉ A, y i = x i
  move : ∀ i ∈ A, dist (x i) (y i) ≤ S ^ (-5*b)
  scale : ∀ i ∈ A, ∀ j ∈ A, S ^ (2*b) * dist (x i) (x j) ≤ dist (y i) (y j)

private theorem internal (h : Isolated x A S b) (he : Expanded x y A S b)
    (hS : 1 < S) (hb : 0 < b) {i j : J} (hi : i ∈ A) (hj : j ∈ A) (hn : i ≠ j) :
    S ^ (2*b) * truncated x (i,j) ≤ truncated y (i,j) := by
  have hp := zero_lt_one.trans hS
  simp only [truncated, ite_eq_right hn]
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans
    (le_min ?_ (he.scale i hi j hj))
  refine (mul_le_mul_of_nonneg_left (h.inner i hi j hj) (by positivity)).trans ?_
  rw [← Real.rpow_add hp]
  exact Real.rpow_le_one_of_one_le_of_nonpos hS.le (by linarith)

private theorem separated (h : Isolated x A S b) (he : Expanded x y A S b)
    (hS : 1 < S) (hb : 0 < b) (hlarge : 2 ≤ S ^ b)
    {i j : J} (hi : i ∈ A) (hj : j ∉ A) :
    S ^ (-b) ≤ 2 * dist (y i) (y j) ∧ dist (x i) (x j) ≤ 2 * dist (y i) (y j) := by
  have hp := zero_lt_one.trans hS
  have hu : 2 * S ^ (-5*b) ≤ S ^ (-b) := by
    refine (mul_le_mul_of_nonneg_right hlarge (by positivity)).trans ?_
    rw [← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le hS.le (by linarith)
  rw [he.fixed j hj]
  have ht : dist (x i) (x j) ≤ 2 * dist (y i) (x j) := by
    linarith only [hu, h.outer i hi j hj, he.move i hi, dist_triangle (x i) (y i) (x j)]
  exact ⟨(h.outer i hi j hj).trans ht, ht⟩

private theorem compare (h : Isolated x A S b) (he : Expanded x y A S b)
    (hS : 1 < S) (hb : 0 < b) (hlarge : 2 ≤ S ^ b) (p : J × J) :
    truncated x p ≤ 2 * truncated y p := by
  obtain ⟨i, j⟩ := p
  by_cases hn : i = j
  · simp [truncated, hn]
  by_cases hi : i ∈ A
  · by_cases hj : j ∈ A
    · refine (le_mul_of_one_le_left (truncated_nonneg x (i,j))
        (Real.one_le_rpow hS.le (show 0 ≤ 2*b by positivity))).trans ?_
      exact (internal h he hS hb hi hj hn).trans
        (le_mul_of_one_le_left (truncated_nonneg y _) one_le_two)
    · simp only [truncated, ite_eq_right hn, mul_min_of_nonneg _ _ (zero_le_two : (0 : ℝ) ≤ 2)]
      exact min_le_min (by norm_num) (separated h he hS hb hlarge hi hj).2
  · by_cases hj : j ∈ A
    · simp only [truncated, ite_eq_right hn, mul_min_of_nonneg _ _ (zero_le_two : (0 : ℝ) ≤ 2)]
      rw [dist_comm (x i), dist_comm (y i)]
      exact min_le_min (by norm_num) (separated h he hS hb hlarge hj hi).2
    · have hx : truncated x (i,j) = truncated y (i,j) := by
        simp only [truncated, he.fixed i hi, he.fixed j hj]
      rw [hx]
      exact le_mul_of_one_le_left (truncated_nonneg _ _) one_le_two

variable [Fintype J]

def product (x : J → X) : ℝ := ∏ p : J × J, truncated x p

theorem product_bounds (hS : 1 < S) (hD : 0 ≤ D)
    (hx : ∀ i j, i ≠ j → S ^ (-D) ≤ dist (x i) (x j)) :
    S ^ (-(D * Fintype.card (J × J))) ≤ product x ∧ product x ≤ 1 := by
  have hp := zero_lt_one.trans hS
  constructor
  · have ht : S ^ (-D) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hS.le (neg_nonpos.mpr hD)
    have he (p : J × J) : S ^ (-D) ≤ truncated x p := by
      unfold truncated
      split
      · exact ht
      · exact le_min ht (hx _ _ ‹_›)
    rw [← neg_mul, Real.rpow_mul_natCast hp.le]
    simpa only [prod_const, card_univ, product] using prod_le_prod₀ (s := univ) (fun _ _ => by positivity : ∀ _ ∈
        (univ : Finset (J × J)), 0 ≤ S ^ (-D)) (fun p _ => he p)
  · have he (p : J × J) : truncated x p ≤ 1 := by
      unfold truncated
      split
      · exact le_rfl
      · exact min_le_left _ _
    simpa only [prod_const_one, product] using prod_le_prod₀ (s := univ)
      (fun p _ => truncated_nonneg x p) (fun p _ => he p)

/-- One internal pair gains two powers of `S^b`. The first covers all
the factors of two from crossing pairs. The second remains as progress. -/
theorem growth (h : Isolated x A S b) (he : Expanded x y A S b)
    (hS : 1 < S) (hb : 0 < b) (hlarge : 2 ≤ S ^ b)
    (hsize : 2 ^ Fintype.card (J × J) ≤ S ^ b) :
    product x * S ^ b ≤ product y := by
  obtain ⟨i, hi, j, hj, hn⟩ := h.pair
  have hp := zero_lt_one.trans hS
  have hg : S ^ (2*b) * product x ≤ ∏ p : J × J, 2 * truncated y p := by
    rw [product, ← mul_prod_erase _ _ (mem_univ (i,j)),
      ← mul_prod_erase _ (fun p => 2 * truncated y p) (mem_univ (i,j)), ← mul_assoc]
    exact mul_le_mul ((internal h he hS hb hi hj hn).trans
      (le_mul_of_one_le_left (truncated_nonneg _ _) one_le_two))
      (prod_le_prod₀ (fun p _ => truncated_nonneg x p)
        (fun p _ => compare h he hS hb hlarge p))
      (prod_nonneg fun p _ => truncated_nonneg _ _)
      (mul_nonneg zero_le_two (truncated_nonneg _ _))
  rw [prod_mul_distrib, prod_const, card_univ] at hg
  have hpy : 0 ≤ product y := prod_nonneg fun _ _ => truncated_nonneg y _
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hp b)
  rw [mul_left_comm, ← Real.rpow_add hp, ← two_mul, mul_comm (product x)]
  exact hg.trans (mul_le_mul_of_nonneg_right hsize hpy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Geometry
