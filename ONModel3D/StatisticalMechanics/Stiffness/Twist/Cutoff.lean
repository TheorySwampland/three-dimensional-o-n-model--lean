module

public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Direction
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! Two families of finitely supported cutoffs. The product of three triangles
counts pairs of sites of a cube by their difference, so its transform is a
positive average. The flat cutoff equals one up to its radius. Both vary by
the inverse radius under a lattice step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Twist

theorem abs_max_sub_le (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  rw [max_comm 0 a, max_comm 0 b]
  exact abs_max_sub_max_le_abs a b 0

/-- One factor of the triangular cutoff. -/
def tent (n : ℕ) (t : ℤ) : ℝ := max 0 (1 - |(t : ℝ)| / (n + 1))

theorem tent_nonneg (n : ℕ) (t : ℤ) : 0 ≤ tent n t := le_max_left _ _

theorem tent_le_one (n : ℕ) (t : ℤ) : tent n t ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (by positivity))

theorem tent_neg (n : ℕ) (t : ℤ) : tent n (-t) = tent n t := by
  rw [tent, Int.cast_neg, abs_neg, tent]

theorem tent_step (n : ℕ) (s t : ℤ) (h : |t - s| ≤ 1) : |tent n t - tent n s| ≤ 1 / (n + 1) := by
  refine (abs_max_sub_le _ _).trans ?_
  have hn : (0:ℝ) < n + 1 := by positivity
  rw [show 1 - |(t:ℝ)| / (n+1) - (1 - |(s:ℝ)| / (n+1)) = (|(s:ℝ)| - |(t:ℝ)|) / (n+1) by ring,
    abs_div, abs_of_pos hn]
  refine div_le_div_of_nonneg_right ((abs_abs_sub_abs_le_abs_sub _ _).trans ?_) hn.le
  rw [abs_sub_comm]
  exact_mod_cast h

/-- The triangular cutoff in three dimensions. -/
def fejer (n : ℕ) (x : Site) : ℝ := ∏ i, tent n (x i)

theorem fejer_nonneg (n : ℕ) (x : Site) : 0 ≤ fejer n x :=
  Finset.prod_nonneg fun i _ => tent_nonneg n (x i)

theorem fejer_le_one (n : ℕ) (x : Site) : fejer n x ≤ 1 :=
  Finset.prod_le_one₀ (fun i _ => tent_nonneg n (x i)) fun i _ => tent_le_one n (x i)

theorem fejer_neg (n : ℕ) (x : Site) : fejer n (-x) = fejer n x :=
  Finset.prod_congr rfl fun i _ => tent_neg n (x i)

theorem fejer_eq_zero {n : ℕ} {x : Site} (h : (n:ℝ) + 1 ≤ ‖x‖) : fejer n x = 0 := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 3))
    Finset.univ_nonempty (fun i => ‖x i‖₊)
  have hx : ‖x‖ = |(x i : ℝ)| := by rw [Pi.norm_def, hi, coe_nnNorm, Int.norm_eq_abs]
  refine Finset.prod_eq_zero (Finset.mem_univ i) (max_eq_left ?_)
  rw [hx] at h
  exact sub_nonpos.mpr ((one_le_div (by positivity)).mpr h)

theorem fejer_support (n : ℕ) : (fejer n).support.Finite :=
  (cube (n+1)).finite_toSet.subset fun x hx => by
    refine Finset.mem_coe.mpr (mem_cube.mpr ?_)
    by_contra h
    exact hx (fejer_eq_zero (by push_cast at h; linarith only [h]))

theorem tendsto_fejer (x : Site) : Filter.Tendsto (fun n => fejer n x) Filter.atTop (nhds 1) := by
  have h (i : Fin 3) : Filter.Tendsto (fun n => tent n (x i)) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun n : ℕ => |(x i : ℝ)| / ((n:ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have h2 := (tendsto_const_nhds (x := (0:ℝ))).max ((tendsto_const_nhds (x := (1:ℝ))).sub h1)
    rw [sub_zero, max_eq_right (zero_le_one (α := ℝ))] at h2
    exact h2
  have hp := tendsto_finsetProd (Finset.univ : Finset (Fin 3)) fun i _ => h i
  rw [Finset.prod_const_one] at hp
  exact hp

private theorem prod_step {a b : Fin 3 → ℝ} {d : ℝ} (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1) (h : ∀ i, |a i - b i| ≤ d) :
    |∏ i, a i - ∏ i, b i| ≤ 3 * d := by
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  have he : a 0 * a 1 * a 2 - b 0 * b 1 * b 2 =
      (a 0 - b 0) * (a 1 * a 2) + (a 1 - b 1) * (b 0 * a 2) + (a 2 - b 2) * (b 0 * b 1) := by ring
  have hm {r s t : ℝ} (h : |r| ≤ d) (hs : 0 ≤ s ∧ s ≤ 1) (ht : 0 ≤ t ∧ t ≤ 1) :
      |r * (s * t)| ≤ d := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hs.1 ht.1)]
    exact (mul_le_of_le_one_right (abs_nonneg r) ((mul_le_of_le_one_right hs.1 ht.2).trans hs.2)).trans h
  rw [he]
  refine (abs_add_three _ _ _).trans ?_
  linarith only [hm (h 0) (ha 1) (ha 2), hm (h 1) (hb 0) (ha 2), hm (h 2) (hb 0) (hb 1)]

theorem fejer_step (n : ℕ) (v : Dir) (x : Site) :
    |fejer n (x + vec v) - fejer n x| ≤ 9 / weight x := by
  have hn : (0:ℝ) < n + 1 := by positivity
  have hw := weight_pos x
  by_cases hx : (n:ℝ) + 2 ≤ ‖x‖
  · have h1 : ‖x‖ ≤ ‖x + vec v‖ + 1 := by
      have := norm_sub_le (x + vec v) (vec v)
      rw [add_sub_cancel_right] at this
      linarith only [this, norm_vec_le v]
    rw [fejer_eq_zero (by linarith only [h1, hx]), fejer_eq_zero (by linarith only [hx]), sub_zero,
      abs_zero]
    positivity
  have h (i : Fin 3) : |tent n ((x + vec v) i) - tent n (x i)| ≤ 1 / (n+1) := by
    refine tent_step n _ _ ?_
    rw [Pi.add_apply, add_sub_cancel_left]
    have h2 := (abs_apply_le (vec v) i).trans (norm_vec_le v)
    exact_mod_cast h2
  have h3 := prod_step (fun i => ⟨tent_nonneg n _, tent_le_one n _⟩)
    (fun i => ⟨tent_nonneg n _, tent_le_one n _⟩) h
  refine h3.trans ?_
  rw [mul_one_div, div_le_div_iff₀ hn hw, weight]
  linarith only [hx, not_le.mp hx]

/-- The cutoff equal to one up to radius `R` and zero beyond `2 * R`. -/
def flat (R : ℕ) (x : Site) : ℝ := min 1 (max 0 (2 - ‖x‖ / R))

variable {R : ℕ}

theorem flat_nonneg (R : ℕ) (x : Site) : 0 ≤ flat R x := le_min zero_le_one (le_max_left _ _)

theorem flat_le_one (R : ℕ) (x : Site) : flat R x ≤ 1 := min_le_left _ _

theorem flat_eq_one (hR : 0 < R) {x : Site} (h : ‖x‖ ≤ R) : flat R x = 1 := by
  have hr : (0:ℝ) < R := Nat.cast_pos.mpr hR
  refine min_eq_left (le_max_of_le_right ?_)
  linarith only [(div_le_one hr).mpr h]

theorem flat_eq_zero (hR : 0 < R) {x : Site} (h : 2 * (R:ℝ) ≤ ‖x‖) : flat R x = 0 := by
  have hr : (0:ℝ) < R := Nat.cast_pos.mpr hR
  rw [flat, max_eq_left (sub_nonpos.mpr ((le_div_iff₀ hr).mpr h)), min_eq_right zero_le_one]

theorem flat_support (hR : 0 < R) {x : Site} (h : x ∉ cube (2*R)) : flat R x = 0 := by
  refine flat_eq_zero hR ?_
  rw [mem_cube, not_le] at h
  push_cast at h
  exact h.le

theorem flat_step (hR : 0 < R) (v : Dir) (x : Site) : |flat R (x + vec v) - flat R x| ≤ 1 / R := by
  have hr : (0:ℝ) < R := Nat.cast_pos.mpr hR
  have h1 := abs_min_sub_min_le_max 1 (max 0 (2 - ‖x + vec v‖ / R)) 1 (max 0 (2 - ‖x‖ / R))
  rw [sub_self, abs_zero] at h1
  refine ((h1.trans_eq (max_eq_right (abs_nonneg _))).trans (abs_max_sub_le _ _)).trans ?_
  rw [show 2 - ‖x + vec v‖ / R - (2 - ‖x‖ / R) = (‖x‖ - ‖x + vec v‖) / R by ring, abs_div,
    abs_of_pos hr]
  refine div_le_div_of_nonneg_right ((abs_norm_sub_norm_le _ _).trans ?_) hr.le
  rw [sub_add_cancel_left, norm_neg]
  exact norm_vec_le v

/-- The complement of the flat cutoff only contributes beyond its radius. -/
theorem flat_error (hR : 2 ≤ R) (x : Site) :
    |1 - flat R x| / weight x ^ 4 + (∑ v : Dir, |(1 - flat R (x + vec v)) - (1 - flat R x)|) /
      weight x ^ 3 ≤ 37 * if ((R-1 : ℕ) : ℝ) ≤ ‖x‖ then (weight x ^ 4)⁻¹ else 0 := by
  have hR0 : 0 < R := by omega
  have hr : (2:ℝ) ≤ R := by exact_mod_cast hR
  have hw := weight_pos x
  have hc : ((R-1 : ℕ) : ℝ) = R - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hv (v : Dir) : ‖x + vec v‖ ≤ ‖x‖ + 1 :=
    (norm_add_le _ _).trans (add_le_add_right (norm_vec_le v) _)
  have hv' (v : Dir) : ‖x‖ ≤ ‖x + vec v‖ + 1 := by
    have := norm_sub_le (x + vec v) (vec v)
    rw [add_sub_cancel_right] at this
    linarith only [this, norm_vec_le v]
  simp only [sub_sub_sub_cancel_left]
  rw [hc]
  split_ifs with h
  · have h1 : |1 - flat R x| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (flat_le_one R x))]
      exact sub_le_self _ (flat_nonneg R x)
    have h2 (v : Dir) : |flat R x - flat R (x + vec v)| ≤ 4 / weight x := by
      by_cases h3 : 2 * (R:ℝ) + 1 ≤ ‖x‖
      · rw [flat_eq_zero hR0 (by linarith only [h3]),
          flat_eq_zero hR0 (by linarith only [h3, hv' v]), sub_zero, abs_zero]
        positivity
      · rw [abs_sub_comm]
        refine (flat_step hR0 v x).trans ?_
        rw [div_le_div_iff₀ (by linarith only [hr]) hw, weight]
        linarith only [h3, hr]
    have h3 : ∑ v : Dir, |flat R x - flat R (x + vec v)| ≤ 36 / weight x := by
      refine (Finset.sum_le_sum fun v _ => h2 v).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      ring
    have h4 := div_le_div_of_nonneg_right h1 (pow_nonneg hw.le 4)
    have h5 := div_le_div_of_nonneg_right h3 (pow_nonneg hw.le 3)
    rw [div_div, ← pow_succ'] at h5
    refine (add_le_add h4 h5).trans_eq ?_
    ring
  · have h0 := not_le.mp h
    have h1 : flat R x = 1 := flat_eq_one hR0 (by linarith only [h0])
    have h2 (v : Dir) : flat R (x + vec v) = 1 := flat_eq_one hR0 (by linarith only [h0, hv v])
    simp [h1, h2]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Twist
end
