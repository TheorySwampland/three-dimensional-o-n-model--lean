module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Gram
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Bulk

/-! The two-scale inequality for the second charge between two finite windows,
non-gaussianity/reconnect/product.md, (3)–(6). The triangle inequality for a
third label of the same sign replaces the one-visit matrix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product

open MeasureTheory
open Threshold (BoundaryState)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The Cauchy inequality between two windows. -/
theorem gram_windows (hij : i ≠ j) (hN : N.val ≤ 4) (h : BoundaryState β ν) (o : Site)
    (A B : Finset Site) :
    (∑ a ∈ A, ∑ b ∈ B, gram i j ν o a b) ^ 2 ≤
      (∑ a ∈ A, ∑ b ∈ A, gram i j ν o a b) * ∑ a ∈ B, ∑ b ∈ B, gram i j ν o a b := by
  classical
  have hc := gram_cauchy hij hN h o (A ∪ B) (fun a => if a ∈ A then 1 else 0)
    (fun b => if b ∈ B then 1 else 0)
  have hA : (A ∪ B) ∩ A = A := Finset.inter_eq_right.mpr Finset.subset_union_left
  have hB : (A ∪ B) ∩ B = B := Finset.inter_eq_right.mpr Finset.subset_union_right
  have he (C D : Finset Site) (hC : (A ∪ B) ∩ C = C) (hD : (A ∪ B) ∩ D = D) :
      ∑ a ∈ A ∪ B, ∑ b ∈ A ∪ B, (if a ∈ C then (1 : ℝ) else 0) * (if b ∈ D then 1 else 0) *
        gram i j ν o a b = ∑ a ∈ C, ∑ b ∈ D, gram i j ν o a b := by
    have h1 (a : Site) : ∑ b ∈ A ∪ B, (if a ∈ C then (1 : ℝ) else 0) * (if b ∈ D then 1 else 0) *
        gram i j ν o a b = if a ∈ C then ∑ b ∈ D, gram i j ν o a b else 0 := by
      by_cases ha : a ∈ C
      · simp only [ha, ite_true, one_mul, ite_mul, zero_mul, Finset.sum_ite_mem, hD]
      · simp only [ha, ite_false, zero_mul, Finset.sum_const_zero]
    simp only [h1, Finset.sum_ite_mem, hC]
  rw [he A B hA hB, he A A hA hA, he B B hB hB] at hc
  exact hc

/-- The averaged triangle inequality for a third label. -/
theorem triple_average (hij : i ≠ j) (h : BoundaryState β ν) {A : Finset Site} {a q : ℝ}
    {w : Site} (hq : q ≤ charge i j 1 ν w) (hA : ∀ u ∈ A, charge i j 1 ν u ≤ a) :
    q * ∑ p ∈ A ×ˢ A, Growth.triple i j ν 0 p.1 p.2 ≤
      4 * A.card * a * ∑ u ∈ A, Growth.triple i j ν 0 u w := by
  have hn := nonneg hij h
  have hs (p : Site × Site) (hp : p ∈ A ×ˢ A) : q * Growth.triple i j ν 0 p.1 p.2 ≤
      2 * (a * Growth.triple i j ν 0 p.1 w) + 2 * (a * Growth.triple i j ν 0 p.2 w) := by
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    have ht := triangle hij h 0 p.1 p.2 w
    simp only [sub_zero] at ht
    have a1 := mul_le_mul_of_nonneg_right hq (hn {0, 0} {p.1, p.2})
    have a2 := mul_le_mul_of_nonneg_right (hA _ h2) (hn {0, 0} {p.1, w})
    have a3 := mul_le_mul_of_nonneg_right (hA _ h1) (hn {0, 0} {p.2, w})
    exact a1.trans (ht.trans (add_le_add (mul_le_mul_of_nonneg_left a2 zero_le_two)
      (mul_le_mul_of_nonneg_left a3 zero_le_two)))
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum hs).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_product, Finset.sum_product]
  simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  ring

/-- A window against itself. -/
theorem gram_self_le (h : BoundaryState β ν) {A : Finset Site} {b y : ℝ}
    (hb : ∀ u ∈ A, ∀ v ∈ A, Growth.triple i j ν 0 u v ≤ b)
    (hy : ∀ u ∈ A, ∑ v ∈ A, charge i j 1 ν (v - u) ≤ y) (hb0 : 0 ≤ b) :
    ∑ u ∈ A, ∑ v ∈ A, gram i j ν 0 u v ≤ A.card * (b * y) := by
  have hr (u : Site) (hu : u ∈ A) : ∑ v ∈ A, gram i j ν 0 u v ≤ b * y := by
    refine (Finset.sum_le_sum fun v hv => ?_).trans
      ((Finset.mul_sum A (fun v => charge i j 1 ν (v - u)) b).symm.trans_le
        (mul_le_mul_of_nonneg_left (hy u hu) hb0))
    rw [gram, Growth.table_pair h.stationary, mul_comm b]
    exact mul_le_mul_of_nonneg_left (hb u hu v hv) (charge_nonneg h _)
  have := Finset.sum_le_card_nsmul _ _ _ hr
  rwa [nsmul_eq_mul] at this

/-- The two-scale inequality for an inner window `A` and an outer window `W`. -/
theorem two_scale (hij : i ≠ j) (hN : N.val ≤ 4) (h : BoundaryState β ν) {A W : Finset Site}
    {q a t bA bW yA yW : ℝ} (hq : 0 ≤ q) (ht : 0 ≤ t) (ha : 0 ≤ a) (hW : W.Nonempty)
    (hbA : 0 ≤ bA) (hbW : 0 ≤ bW)
    (hG : ∀ u ∈ A, ∀ w ∈ W, q ≤ charge i j 1 ν (w - u)) (hw : ∀ w ∈ W, q ≤ charge i j 1 ν w)
    (hu : ∀ u ∈ A, charge i j 1 ν u ≤ a)
    (hA : ∀ u ∈ A, ∀ v ∈ A, Growth.triple i j ν 0 u v ≤ bA)
    (hWW : ∀ u ∈ W, ∀ v ∈ W, Growth.triple i j ν 0 u v ≤ bW)
    (hyA : ∀ u ∈ A, ∑ v ∈ A, charge i j 1 ν (v - u) ≤ yA)
    (hyW : ∀ u ∈ W, ∑ v ∈ W, charge i j 1 ν (v - u) ≤ yW)
    (hS : t ≤ ∑ p ∈ A ×ˢ A, Growth.triple i j ν 0 p.1 p.2) :
    W.card * (q ^ 4 * t ^ 2) ≤ 16 * A.card ^ 3 * a ^ 2 * (bA * yA) * (bW * yW) := by
  have hn := nonneg hij h
  have hWc : (0 : ℝ) < W.card := Nat.cast_pos.mpr hW.card_pos
  have hAc : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have hx : W.card * (q * (q * t)) ≤ 4 * A.card * a *
      ∑ u ∈ A, ∑ w ∈ W, gram i j ν 0 u w := by
    rw [Finset.sum_comm, Finset.mul_sum, ← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun w hwW => ?_
    have h1 := (mul_le_mul_of_nonneg_left hS hq).trans (triple_average hij h (hw w hwW) hu)
    have h2 : q * ∑ u ∈ A, Growth.triple i j ν 0 u w ≤ ∑ u ∈ A, gram i j ν 0 u w := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u huA => ?_
      rw [gram, Growth.table_pair h.stationary]
      exact mul_le_mul_of_nonneg_right (hG u huA w hwW) (hn _ _)
    have h3 := mul_le_mul_of_nonneg_left h1 hq
    have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * (A.card : ℝ) * a by positivity)
    linarith only [h3, h4]
  have hc := gram_windows hij hN h 0 A W
  have g1 := gram_self_le h hA hyA hbA
  have g2 := gram_self_le h hWW hyW hbW
  have g0 : 0 ≤ ∑ u ∈ W, ∑ v ∈ W, gram i j ν 0 u v :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => mul_nonneg (hn _ _) (hn _ _)
  have g3 : 0 ≤ ∑ u ∈ A, ∑ v ∈ A, gram i j ν 0 u v :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => mul_nonneg (hn _ _) (hn _ _)
  have h5 := hc.trans (mul_le_mul g1 g2 g0 (g3.trans g1))
  have h6 := pow_le_pow_left₀ (by positivity) hx 2
  rw [mul_pow (4 * (A.card : ℝ) * a)] at h6
  have h7 := h6.trans (mul_le_mul_of_nonneg_left h5 (sq_nonneg _))
  refine le_of_mul_le_mul_left ?_ hWc
  linarith only [h7]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product
end
