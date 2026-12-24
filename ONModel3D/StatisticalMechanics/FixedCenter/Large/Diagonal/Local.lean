module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal.Transfer

/-! Moving one charge across an edge at a site or at its neighbours changes the
second moment at the site by a bounded factor. The bound uses only the
strengths near the site, uniform-phase-diagram/arm/diagonal.md, lines 84–96. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal

variable {V : Type} [Fintype V] [DecidableEq V] {B : V → V → ℝ} {R : V → ℝ}

/-- The strength of a pair at the given radii. -/
def joint (B : V → V → ℝ) (R : V → ℝ) (x y : V) : ℝ := B x y * (R x * R y)

/-- Two units at `i` against two units at `g`. -/
def twice (g i : V) : V → ℤ := one i + one i - one g - one g

/-- One unit at `i` and one at `w` against two units at `g`. -/
def mid (g i w : V) : V → ℤ := one i + one w - one g - one g

omit [Fintype V] [DecidableEq V] in
theorem joint_nonneg (hB : Coupling B) (hR : ∀ x, 0 ≤ R x) (x y : V) : 0 ≤ joint B R x y :=
  mul_nonneg (hB.nonneg x y) (mul_nonneg (hR x) (hR y))

omit [Fintype V] [DecidableEq V] in
theorem joint_comm (hB : Coupling B) (x y : V) : joint B R x y = joint B R y x := by
  rw [joint, joint, hB.symm x y, mul_comm (R x)]

theorem corr_hop_comm (x y : V) : corr B R (hop x y) = corr B R (hop y x) := by
  rw [← corr_neg, hop_neg]

theorem corr_twice (g i : V) : corr B R (one g + one g - one i - one i) = corr B R (twice g i) := by
  rw [← corr_neg]
  congr 1
  unfold twice
  abel

theorem corr_mid (g i w : V) : corr B R (one g + one g - one i - one w) = corr B R (mid g i w) := by
  rw [← corr_neg]
  congr 1
  unfold mid
  abel

theorem corr_mid' (g i w : V) : corr B R (one g + one g - one w - one i) = corr B R (mid g i w) := by
  rw [← corr_mid, sub_right_comm]

/-- Three charges against two units at `g` and one unit at `w`. -/
theorem corr_three (hB : Coupling B) (hR : ∀ x, 0 ≤ R x) (g w x y z : V) :
    corr B R (one x + one y + one z - one w - one g - one g) ≤
      corr B R (one g + one g - one y - one z) * corr B R (hop x w) +
      corr B R (one g + one g - one x - one z) * corr B R (hop y w) +
      corr B R (one g + one g - one x - one y) * corr B R (hop z w) := by
  have h := leg_three hB hR 0 w g g x y z
  simp only [add_zero, corr_zero, mul_one] at h
  refine (le_of_eq ?_).trans h
  rw [← corr_neg]
  congr 1
  abel

omit [DecidableEq V] in
theorem mul_corr_le {a : ℝ} (ha : 0 ≤ a) (r : V → ℤ) : a * corr B R r ≤ a :=
  mul_le_of_le_one_right ha (corr_le_one r)

omit [DecidableEq V] in
theorem half_sum (β p q : V → ℝ) : ∑ w, β w * (1 / 2 * (p w - q w)) =
    1 / 2 * (∑ w, β w * p w) - 1 / 2 * ∑ w, β w * q w := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun w _ => by ring

omit [DecidableEq V] in
theorem sum_joint_le {β q : V → ℝ} {S c : ℝ} (hβ : ∀ w, 0 ≤ β w) (hS : ∑ w, β w ≤ S)
    (hc : 0 ≤ c) (hq : ∀ w, q w ≤ c) : ∑ w, β w * q w ≤ S * c := by
  refine (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hq w) (hβ w)).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hS hc

variable {g i : V} {S : ℝ}

/-- The charges moved away from the site. -/
theorem sum_mid_le (hB : Coupling B) (hR : ∀ x, 0 ≤ R x) (hi : i ≠ g)
    (hS : ∑ w, joint B R i w ≤ S) :
    ∑ w, joint B R i w * corr B R (mid g i w) ≤ (4 + 3 * S) * corr B R (twice g i) := by
  let c := corr B R (twice g i)
  have hc : 0 ≤ c := corr_nonneg hB hR _
  have h := corr_balance (R := R) hB (twice g i) i
  have h1 : ((twice g i) i : ℝ) = 2 := by
    simp [twice, one, Pi.single_eq_of_ne hi]
  have h2 (w : V) : twice g i + hop i w = mid g i w := by
    unfold twice mid hop one
    abel
  have h3 (w : V) : corr B R (twice g i + hop w i) ≤ 3 * c := by
    have h4 := corr_three hB hR g w i i i
    have h5 : twice g i + hop w i = one i + one i + one i - one w - one g - one g := by
      unfold twice hop one
      abel
    rw [h5]
    refine h4.trans ?_
    rw [corr_twice]
    linarith only [mul_corr_le (B := B) (R := R) hc (hop i w)]
  simp only [h2] at h
  change _ = ∑ w, joint B R i w * _ at h
  rw [h1, half_sum] at h
  have h4 := sum_joint_le (joint_nonneg hB hR i) hS (by linarith only [hc] : 0 ≤ 3 * c) h3
  change _ ≤ (4 + 3 * S) * c
  change 2 * c = _ at h
  linarith only [h, h4]

/-- The two-point function across an edge is at least a multiple of its strength. -/
theorem joint_le_corr (hB : Coupling B) (hR : ∀ x, 0 ≤ R x) {y : V} (hy : y ≠ i)
    (hS : ∑ w, joint B R y w ≤ S) :
    joint B R y i ≤ 2 * (1 + S) * corr B R (hop i y) := by
  let c := corr B R (hop i y)
  have hc : 0 ≤ c := corr_nonneg hB hR _
  have h := corr_balance (R := R) hB (hop i y) y
  have h1 : ((hop i y) y : ℝ) = 1 := by
    simp [hop, Pi.single_eq_of_ne hy]
  have h2 (w : V) : corr B R (hop i y + hop w y) ≤ 2 * c := by
    have h3 := leg_two hB hR w i y y
    have h4 : corr B R (hop i y + hop w y) = corr B R (one w + one i - one y - one y) := by
      rw [← corr_neg]
      congr 1
      unfold hop one
      abel
    rw [h4]
    refine h3.trans ?_
    rw [corr_hop_comm y i]
    linarith only [mul_corr_le (B := B) (R := R) hc (hop y w)]
  simp only [hop_add] at h
  change _ = ∑ w, joint B R y w * _ at h
  rw [h1, half_sum] at h
  have h4 := sum_joint_le (joint_nonneg hB hR y) hS (by linarith only [hc] : 0 ≤ 2 * c) h2
  have h5 : joint B R y i ≤ ∑ w, joint B R y w * corr B R (hop i w) := by
    have h6 := Finset.single_le_sum (f := fun w => joint B R y w * corr B R (hop i w))
      (fun w _ => mul_nonneg (joint_nonneg hB hR y w) (corr_nonneg hB hR _)) (Finset.mem_univ i)
    refine le_trans (le_of_eq ?_) h6
    rw [hop_self, corr_zero, mul_one]
  change _ ≤ 2 * (1 + S) * c
  change 1 * c = _ at h
  linarith only [h, h4, h5]

/-- The second moment at a neighbour, times the two-point function across the edge. -/
theorem twice_mul_le (hB : Coupling B) (hR : ∀ x, 0 ≤ R x) (y : V) :
    corr B R (twice g y) * corr B R (hop i y) ≤ 3 * corr B R (mid g i y) := by
  have h := leg_three hB hR (hop i y) i g g y y y
  have h1 : one i + one g + one g - one y - one y - one y + hop i y = -twice g y := by
    unfold twice hop one
    abel
  have h2 : one g + one g - one y - one y + hop i y = -mid g i y := by
    unfold mid hop one
    abel
  rw [h1, h2, hop_add, hop_self, corr_zero, corr_neg, corr_neg] at h
  linarith only [h]

/-- The charges moved away from a neighbour. -/
theorem sum_mid_near_le (hB : Coupling B) (hR : ∀ x, 0 ≤ R x) {y : V} (hy : y ≠ i) (hyg : y ≠ g)
    (hS : ∑ w, joint B R y w ≤ S) :
    ∑ w, joint B R y w * corr B R (mid g i w) ≤
      2 * corr B R (mid g i y) + S * (corr B R (twice g y) + 2 * corr B R (mid g i y)) := by
  let a := corr B R (mid g i y)
  let b := corr B R (twice g y)
  have ha : 0 ≤ a := corr_nonneg hB hR _
  have hb : 0 ≤ b := corr_nonneg hB hR _
  have h := corr_balance (R := R) hB (mid g i y) y
  have h1 : ((mid g i y) y : ℝ) = 1 := by
    simp [mid, one, Pi.single_eq_of_ne hy, Pi.single_eq_of_ne hyg]
  have h2 (w : V) : mid g i y + hop y w = mid g i w := by
    unfold mid hop one
    abel
  have h3 (w : V) : corr B R (mid g i y + hop w y) ≤ b + 2 * a := by
    have h4 := corr_three hB hR g w i y y
    have h5 : mid g i y + hop w y = one i + one y + one y - one w - one g - one g := by
      unfold mid hop one
      abel
    rw [h5]
    refine h4.trans ?_
    rw [corr_twice, corr_mid]
    linarith only [mul_corr_le (B := B) (R := R) hb (hop i w),
      mul_corr_le (B := B) (R := R) ha (hop y w)]
  simp only [h2] at h
  change _ = ∑ w, joint B R y w * _ at h
  rw [h1, half_sum] at h
  have h4 := sum_joint_le (joint_nonneg hB hR y) hS (by linarith only [ha, hb] : 0 ≤ b + 2 * a) h3
  change _ ≤ 2 * a + S * (b + 2 * a)
  change 1 * a = _ at h
  linarith only [h, h4]

/-- The constant of the local estimate. -/
def drift (S k : ℝ) : ℝ := (4 + 3 * S) / k * (2 + 3 * S + 6 * S * (1 + S) / k) + (4 + 5 * S)

theorem drift_nonneg {k : ℝ} (hS : 0 ≤ S) (hk : 0 < k) : 0 ≤ drift S k := by
  unfold drift
  positivity

/-- All moves across the edges at the site or at a neighbour. -/
theorem moves_le (hB : Coupling B) (hR : ∀ x, 0 ≤ R x) (hi : i ≠ g) {k : ℝ} (hk : 0 < k)
    (hS0 : 0 ≤ S) (hSi : ∑ w, joint B R i w ≤ S) {y : V} (hy : y = i ∨
      (y ≠ i ∧ y ≠ g ∧ k ≤ joint B R i y ∧ ∑ w, joint B R y w ≤ S)) :
    ∑ w, joint B R y w * (1 / 2 * (corr B R (twice g i + hop y w) +
      corr B R (twice g i + hop w y))) ≤ drift S k * corr B R (twice g i) := by
  let c := corr B R (twice g i)
  have hc : 0 ≤ c := corr_nonneg hB hR _
  have h1 := sum_mid_le hB hR hi hSi
  have ht (y w : V) : corr B R (twice g i + hop w y) ≤ 2 * corr B R (mid g i y) + c := by
    have h4 := corr_three hB hR g w i i y
    have h5 : twice g i + hop w y = one i + one i + one y - one w - one g - one g := by
      unfold twice hop one
      abel
    rw [h5]
    refine h4.trans ?_
    rw [corr_twice, corr_mid]
    linarith only [mul_corr_le (B := B) (R := R) hc (hop y w),
      mul_corr_le (B := B) (R := R) (corr_nonneg hB hR (mid g i y)) (hop i w)]
  have hsum (y : V) (a b : ℝ) (hb : 0 ≤ b) (hS : ∑ w, joint B R y w ≤ S)
      (h : ∑ w, joint B R y w * corr B R (mid g i w) ≤ a) (hm : corr B R (mid g i y) ≤ b) :
      ∑ w, joint B R y w * (1 / 2 * (corr B R (twice g i + hop y w) +
        corr B R (twice g i + hop w y))) ≤ a + S * (b + c) := by
    have h2 (w : V) : joint B R y w * (1 / 2 * (corr B R (twice g i + hop y w) +
        corr B R (twice g i + hop w y))) ≤
          joint B R y w * corr B R (mid g i w) + joint B R y w * (b + c) := by
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (joint_nonneg hB hR y w)
      linarith only [ht w y, ht y w, hm]
    refine (Finset.sum_le_sum fun w _ => h2 w).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    exact add_le_add h (mul_le_mul_of_nonneg_right hS (add_nonneg hb hc))
  have hd : 0 ≤ (4 + 3 * S) / k * (2 + 3 * S + 6 * S * (1 + S) / k) := by positivity
  rcases hy with rfl | ⟨hyi, hyg, hky, hSy⟩
  · have hm : corr B R (mid g y y) ≤ c := le_rfl
    refine (hsum y _ c hc hSi h1 hm).trans ?_
    change _ ≤ ((4 + 3 * S) / k * (2 + 3 * S + 6 * S * (1 + S) / k) + (4 + 5 * S)) * c
    linarith only [mul_nonneg hd hc]
  · let m := corr B R (mid g i y)
    let b := corr B R (twice g y)
    have hm : 0 ≤ m := corr_nonneg hB hR _
    have hb : 0 ≤ b := corr_nonneg hB hR _
    have h2 : m ≤ (4 + 3 * S) / k * c := by
      have h3 : joint B R i y * m ≤ (4 + 3 * S) * c :=
        (Finset.single_le_sum (f := fun w => joint B R i w * corr B R (mid g i w))
          (fun w _ => mul_nonneg (joint_nonneg hB hR i w) (corr_nonneg hB hR _))
          (Finset.mem_univ y)).trans h1
      rw [div_mul_eq_mul_div, le_div_iff₀ hk, mul_comm]
      exact (mul_le_mul_of_nonneg_right hky hm).trans h3
    have h3 : b ≤ 6 * (1 + S) / k * m := by
      have h4 := joint_le_corr hB hR hyi hSy
      rw [joint_comm hB] at h4
      have h5 := twice_mul_le (g := g) (i := i) hB hR y
      have h6 := mul_le_mul_of_nonneg_right (hky.trans h4) hb
      have h7 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 2 * (1 + S))
      rw [div_mul_eq_mul_div, le_div_iff₀ hk, mul_comm]
      refine h6.trans ?_
      refine le_trans (le_of_eq ?_) (h7.trans (le_of_eq ?_))
      · change _ = 2 * (1 + S) * (b * corr B R (hop i y))
        ring
      · change _ = 6 * (1 + S) * m
        ring
    refine (hsum y _ m hm hSy (sum_mid_near_le hB hR hyi hyg hSy) le_rfl).trans ?_
    change 2 * m + S * (b + 2 * m) + S * (m + c) ≤
      ((4 + 3 * S) / k * (2 + 3 * S + 6 * S * (1 + S) / k) + (4 + 5 * S)) * c
    have h4 : 2 * m + S * (b + 2 * m) + S * m ≤ (2 + 3 * S + 6 * S * (1 + S) / k) * m := by
      have h5 := mul_le_mul_of_nonneg_left h3 hS0
      refine le_trans ?_ (le_of_eq (?_ : (2 + 3 * S) * m + S * (6 * (1 + S) / k * m) = _))
      · linarith only [h5]
      · ring
    have h5 : (2 + 3 * S + 6 * S * (1 + S) / k) * m ≤
        (2 + 3 * S + 6 * S * (1 + S) / k) * ((4 + 3 * S) / k * c) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith only [h4, h5, mul_nonneg hS0 hc, hc]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal
end
