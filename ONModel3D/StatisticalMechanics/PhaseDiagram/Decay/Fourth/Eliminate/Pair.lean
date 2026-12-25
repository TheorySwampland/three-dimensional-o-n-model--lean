module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate.Cut

/-! Two separated small bumps in one pair decouple: the form with a fixed pair is of
lower order than for two bumps at the same point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate

open InnerProductSpace Finset Filter
open scoped ContDiff Laplacian Topology

variable {S : Form} {ρ f g q χ : Space → ℝ}

theorem laplacian_minus {u v : Space → ℝ} (hu : Smooth u) (hv : Smooth v) :
    Δ (u - v) = Δ u - Δ v := funext fun x =>
  ContDiffAt.laplacian_sub (hu.smooth.contDiffAt.of_le (by simp))
    (hv.smooth.contDiffAt.of_le (by simp))

theorem Smooth.minus {u v : Space → ℝ} (hu : Smooth u) (hv : Smooth v) : Smooth (u - v) :=
  ⟨hu.smooth.sub hv.smooth,hu.compact.sub hv.compact⟩

/-- A Laplacian in the first pair and two separated bumps. -/
theorem laplace_small (hS : Homogeneous S) (hs : Separate S) (hρ : Seed ρ) (hq : Smooth q)
    (hg : Window g) (pg : ∀ x, 0 ≤ g x) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ m : ℕ, ∀ n, m ≤ n → ∀ i j : Fin 3 → ℤ, ‖dyadic n i‖ ≤ 8 → ‖dyadic n j‖ ≤ 8 →
      δ ≤ ‖dyadic n i - dyadic n j‖ →
        |S (Δ q) g (tile ρ n i) (tile ρ n j)| ≤ ε * (1/64)^n := by
  obtain ⟨χ,hχ,χ1,_,_,_⟩ := exists_cut (s := 6) (t := 8) (by norm_num) (by norm_num)
  obtain ⟨m,hm⟩ := part_small hS hs hρ hq hg pg hχ hδ (half_pos hε)
  obtain ⟨m',hm'⟩ := exists_pow_lt_of_lt_one (show 0 < δ/14 by positivity)
    (show (1/2:ℝ) < 1 by norm_num)
  refine ⟨max m m',fun n hn i j hi hj hij => ?_⟩
  have p0 : (0:ℝ) < (1/2)^n := by positivity
  have p1 := (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    ((le_max_right m m').trans hn)).trans_lt hm'
  have wt (l : Fin 3 → ℤ) : Window (tile ρ n l) := (tile_smooth hρ.smooth n l).window
  have pt (l : Fin 3 → ℤ) := tile_nonneg hρ n l
  have si := part_smooth hq hχ.smooth n i
  have sj := part_smooth hq hχ.smooth n j
  have one {y d : Space} (h : ‖y - d‖ ≤ 6*(1/2)^n) : χ ((2:ℝ)^n • y - (2:ℝ)^n • d) = 1 := by
    refine χ1 _ ?_
    rw [← scaled_norm n] at h
    exact le_of_mul_le_mul_right h p0
  have zero {y d : Space} (h : 8*(1/2)^n < ‖y - d‖) : χ ((2:ℝ)^n • y - (2:ℝ)^n • d) = 0 := by
    by_contra hn'
    have := mul_le_mul_of_nonneg_right (hχ.inside _ hn') p0.le
    rw [scaled_norm] at this
    linarith
  have h1 := hs (q - part χ q n i - part χ q n j) g (tile ρ n i) (tile ρ n j)
    (Smooth.minus (Smooth.minus hq si) sj) hg (wt i) (wt j) (pt i) (pt j) (2*(1/2)^n)
    (by positivity) (fun x y hy hx => by
      by_contra hc
      have hc := not_le.mp hc
      refine hy ?_
      have hv : (q - part χ q n i - part χ q n j) y = q y * (1 -
          χ ((2:ℝ)^n • y - (2:ℝ)^n • dyadic n i) - χ ((2:ℝ)^n • y - (2:ℝ)^n • dyadic n j)) := by
        simp only [Pi.sub_apply,part]; ring
      rw [hv]
      rcases hx with hx | hx
      · have h2 := tile_far hρ n i x hx
        have h3 : ‖y - dyadic n i‖ ≤ 6*(1/2)^n := by
          have := norm_sub_le (x - dyadic n i) (x - y)
          rw [sub_sub_sub_cancel_left] at this
          linarith
        have h4 : 8*(1/2)^n < ‖y - dyadic n j‖ := by
          have := norm_sub_le (y - dyadic n j) (y - dyadic n i)
          rw [sub_sub_sub_cancel_left] at this
          linarith
        rw [one h3,zero h4]; ring
      · have h2 := tile_far hρ n j x hx
        have h3 : ‖y - dyadic n j‖ ≤ 6*(1/2)^n := by
          have := norm_sub_le (x - dyadic n j) (x - y)
          rw [sub_sub_sub_cancel_left] at this
          linarith
        have h4 : 8*(1/2)^n < ‖y - dyadic n i‖ := by
          have := norm_sub_le (y - dyadic n j) (y - dyadic n i)
          rw [sub_sub_sub_cancel_left] at this
          linarith
        rw [one h3,zero h4]; ring)
  rw [laplacian_minus (Smooth.minus hq si) sj,laplacian_minus hq si,sub_first,sub_first] at h1
  have h2 := hm n ((le_max_left _ _).trans hn) i j hi hj hij
  have h3 := hm n ((le_max_left _ _).trans hn) j i hj hi (by rwa [norm_sub_rev])
  rw [hS.swap_right] at h3
  have h4 : S (Δ q) g (tile ρ n i) (tile ρ n j) =
      S (Δ (part χ q n i)) g (tile ρ n i) (tile ρ n j) +
        S (Δ (part χ q n j)) g (tile ρ n i) (tile ρ n j) := by linarith
  rw [h4]
  exact (abs_add_le _ _).trans ((add_le_add h2 h3).trans_eq (by ring))

/-- Two separated bumps in one pair and the seed in the other pair. -/
theorem separated_small (hS : Homogeneous S) (hs : Separate S) (hρ : Seed ρ) {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ m : ℕ, ∀ n, m ≤ n → ∀ i j : Fin 3 → ℤ, ‖dyadic n i‖ ≤ 8 → ‖dyadic n j‖ ≤ 8 →
      δ ≤ ‖dyadic n i - dyadic n j‖ →
        S ρ ρ (tile ρ n i) (tile ρ n j) ≤ ε * (1/64)^n := by
  obtain ⟨C,pC,hC⟩ := exists_tile_bound hS hs hρ
  obtain ⟨M,pM,hM⟩ := hρ.smooth.exists_bound
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (show 0 < ε/(2*(C*M^2+1)) by positivity)
    (show (1/4:ℝ) < 1 by norm_num)
  have h2k : (0:ℝ) < 2^k := by positivity
  obtain ⟨q,hq,lq⟩ := hρ.source ((2:ℝ)^k)⁻¹ (inv_pos.mpr h2k)
  rw [inv_inv,max_eq_right (one_le_pow₀ (by norm_num))] at hq
  let r : Space → ℝ := fun x => (((2:ℝ)^k)⁻¹)^3 * ρ (((2:ℝ)^k)⁻¹ • x - 0)
  have wρ := hρ.smooth.window
  have wr : Window r := (hρ.smooth.affine (inv_ne_zero h2k.ne') 0).window.smul ((((2:ℝ)^k)⁻¹)^3)
  have pr (x : Space) : 0 ≤ r x := mul_nonneg (by positivity) (hρ.nonneg _)
  have er : ρ = r - Δ q := funext fun x => by rw [Pi.sub_apply,lq]; ring
  obtain ⟨m,hm⟩ := laplace_small hS hs hρ hq.smooth (wr.add wρ)
    (fun x => add_nonneg (pr x) (hρ.nonneg x)) hδ (half_pos hε)
  refine ⟨m,fun n hn i j hi hj hij => ?_⟩
  have wt (l : Fin 3 → ℤ) : Window (tile ρ n l) := (tile_smooth hρ.smooth n l).window
  have h1 := hm n hn i j hi hj hij
  have i8 : (((2:ℝ)^k)⁻¹)^3 = (1/8)^k := by
    rw [← inv_pow,← pow_mul,mul_comm,pow_mul]; norm_num
  have hr : ∀ x, |r x| ≤ (1/8)^k * M * disk (8*2^k) x := by
    refine le_disk (fun x => ?_) fun x hx => ?_
    · rw [show r x = (1/8)^k * ρ (((2:ℝ)^k)⁻¹ • x - 0) by rw [← i8],abs_mul,
        abs_of_nonneg (show (0:ℝ) ≤ (1/8)^k by positivity)]
      exact mul_le_mul_of_nonneg_left (hM _) (by positivity)
    · have h2 := hρ.far _ (right_ne_zero_of_mul hx)
      rw [sub_zero,norm_smul,Real.norm_of_nonneg (inv_pos.mpr h2k).le,inv_mul_le_iff₀ h2k] at h2
      linarith
  have h16 : (8:ℝ) ≤ 8*2^k := by linarith [one_le_pow₀ (n := k) (show (1:ℝ) ≤ 2 by norm_num)]
  have e1 (l : Fin 3 → ℤ) (hl : ‖dyadic n l‖ ≤ 8) :
      √(S r r (tile ρ n l) (tile ρ n l)) ≤ √(C * M^2 * (1/4)^k * (1/64)^n) := by
    refine Real.sqrt_le_sqrt ((hC n k l _ r (by positivity) wr (hl.trans h16) hr).trans_eq ?_)
    have h3 : (((1:ℝ)/8)^k)^2 * 16^k = (1/4)^k := by
      rw [← pow_mul,mul_comm k,pow_mul,← mul_pow]; norm_num
    linear_combination (C * M^2 * (1/64)^n) * h3
  have h2 := (pair_cauchy hS.toPositive wr (wt i) (wt j) pr).trans
    (mul_le_mul (e1 i hi) (e1 j hj) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [Real.mul_self_sqrt (by positivity)] at h2
  have h3 : C * M^2 * (1/4)^k ≤ ε/2 := by
    have h4 := (lt_div_iff₀ (by positivity)).mp hk
    have : (0:ℝ) ≤ (1/4)^k := by positivity
    linarith
  have h5 := mul_le_mul_of_nonneg_right h3 (show (0:ℝ) ≤ (1/64)^n by positivity)
  have h6 : S ρ ρ (tile ρ n i) (tile ρ n j) = S r r (tile ρ n i) (tile ρ n j) -
      S (Δ q) (r + ρ) (tile ρ n i) (tile ρ n j) := by
    have h7 : S (Δ q) ρ (tile ρ n i) (tile ρ n j) = S r ρ (tile ρ n i) (tile ρ n j) -
        S ρ ρ (tile ρ n i) (tile ρ n j) := by
      rw [show Δ q = r - ρ by rw [lq]; rfl,sub_first]
    have h8 : S (Δ q) r (tile ρ n i) (tile ρ n j) = S r r (tile ρ n i) (tile ρ n j) -
        S r ρ (tile ρ n i) (tile ρ n j) := by
      rw [show Δ q = r - ρ by rw [lq]; rfl,sub_first,hS.swap ρ r]
    have h9 : S (Δ q) (r + ρ) (tile ρ n i) (tile ρ n j) = S (Δ q) r (tile ρ n i) (tile ρ n j) +
        S (Δ q) ρ (tile ρ n i) (tile ρ n j) := by
      simp only [map_add,LinearMap.add_apply]
    linarith
  rw [h6]
  linarith [le_abs_self (S r r (tile ρ n i) (tile ρ n j)),
    neg_abs_le (S (Δ q) (r + ρ) (tile ρ n i) (tile ρ n j))]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate
end
