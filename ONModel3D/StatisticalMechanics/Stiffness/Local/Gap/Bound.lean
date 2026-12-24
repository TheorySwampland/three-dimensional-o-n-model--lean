module

public import ONModel3D.StatisticalMechanics.Stiffness.Local.Gap.Class
import Mathlib.Tactic.Linarith

/-! The variance on the cube is at most the weighted Dirichlet form, for a function
whose increments are dominated by those of `T`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local.Gap

open Filter MeasureTheory
open scoped Classical Topology unitInterval

variable {V : Type} [Fintype V] {W T : (V → ℝ) → ℝ} {v D S : V → (V → ℝ) → ℝ} {c : V → ℝ}
  {F : (V → ℝ) → ℝ} {G : V → (V → ℝ) → ℝ} {K : ℝ}

/-- The second moment of `T` on the grid is of the order of the number of points. -/
theorem exists_square_bound (hW : Continuous W) (hT : Continuous T) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
    pair (weight W n) (fun u => T (point n u) - center W T n)
      (fun u => T (point n u) - center W T n) ≤ C * size V n := by
  obtain ⟨M, hM, hM'⟩ := exists_grid_bound hT
  obtain ⟨E, hE, hE'⟩ := exists_grid_bound (Real.continuous_exp.comp hW)
  refine ⟨E * M ^ 2, by positivity, fun n => ?_⟩
  rw [center_sq]
  refine (sub_le_self _ (div_nonneg (sq_nonneg _) (weight_total_pos W n).le)).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => E * M ^ 2) fun u _ => ?_).trans_eq ?_
  · have h1 := abs_le.mp (hM' _ (point_cube n u))
    exact mul_le_mul ((le_abs_self _).trans (hE' _ (point_cube n u)))
      (by nlinarith) (mul_self_nonneg _) hE
  · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_grid, mul_comm]

theorem abs_center_le {M : ℝ} (hM : ∀ t ∈ Set.Icc (0 : V → ℝ) 1, |F t| ≤ M) (n : ℕ) :
    |center W F n| ≤ M := by
  have hZ := weight_total_pos W n
  rw [center, abs_div, abs_of_pos hZ, div_le_iff₀ hZ, pair, pair, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  have hw := weight_pos W n u
  simp only [Pi.one_apply, mul_one]
  rw [abs_mul, abs_of_pos hw, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hM _ (point_cube n u)) hw.le

/-- The limit of the upper bounds for the Dirichlet forms. -/
theorem tendsto_form_bound (hW : Continuous W) (hG : ∀ i, Continuous (G i)) (c : V → ℝ) (η : ℝ) :
    Tendsto (fun n => (∑ u : V → Fin (n + 2), ∑ i, c i *
      ((Real.exp (W (point n u)) + η) * (G i (point n u) + η))) / size V n) atTop
      (𝓝 (cubeIntegral fun t => ∑ i, c i * ((Real.exp (W t) + η) * (G i t + η)))) :=
  tendsto_grid (f := fun t => ∑ i, c i * ((Real.exp (W t) + η) * (G i t + η)))
    (continuous_finsetSum _ fun i _ => continuous_const.mul
      (((Real.continuous_exp.comp hW).add_const η).mul ((hG i).add_const η)))

theorem Drift.class_bound (h : Drift W T v D S c) (hF : Tame T F G K) :
    cubeIntegral (fun t => Real.exp (W t) * F t ^ 2) -
        cubeIntegral (fun t => Real.exp (W t) * F t) ^ 2 /
          cubeIntegral (fun t => Real.exp (W t)) ≤
      cubeIntegral fun t => ∑ i, c i * (Real.exp (W t) * G i t) := by
  by_contra! hlt
  set X := cubeIntegral (fun t => Real.exp (W t) * F t ^ 2) -
        cubeIntegral (fun t => Real.exp (W t) * F t) ^ 2 /
          cubeIntegral (fun t => Real.exp (W t))
  set Y := cubeIntegral fun t => ∑ i, c i * (Real.exp (W t) * G i t)
  have hY : 0 ≤ Y := integral_nonneg fun x => Finset.sum_nonneg fun i _ =>
    mul_nonneg (h.pos i).le (mul_nonneg (Real.exp_pos _).le (hF.nonnegG i _))
  have hX : 0 < X := hY.trans_lt hlt
  let θ := (Y / X + 1) / 2
  have hYX : Y / X < 1 := (div_lt_one hX).mpr hlt
  have hθ : θ < 1 := by simp only [θ]; linarith
  have hθ0 : 0 ≤ θ := by
    have := div_nonneg hY hX.le
    simp only [θ]
    linarith
  have hYθ : Y < θ * X := by
    have h1 : Y / X < θ := by simp only [θ]; linarith
    rwa [div_lt_iff₀ hX] at h1
  -- choose a small excess in the bound of the Dirichlet form
  obtain ⟨η, hη, hYη⟩ : ∃ η : ℝ, 0 < η ∧ (cubeIntegral fun t =>
      ∑ i, c i * ((Real.exp (W t) + η) * (G i t + η))) < θ * X := by
    have hcont : Continuous fun η : ℝ => cubeIntegral fun t =>
        ∑ i, c i * ((Real.exp (W t) + η) * (G i t + η)) := by
      refine continuous_parametric_integral_of_continuous (s := Set.univ) ?_ isCompact_univ
        |>.congr fun η => by rw [setIntegral_univ]; rfl
      refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
      have hp : Continuous fun p : ℝ × (V → I) => fun j => (p.2 j).val :=
        continuous_pi fun j => continuous_subtypeVal.comp
          ((continuous_apply j).comp continuous_snd)
      exact ((Real.continuous_exp.comp (h.contW.comp hp)).add continuous_fst).mul
        (((hF.contG i).comp hp).add continuous_fst)
    have h0 : (cubeIntegral fun t => ∑ i, c i * ((Real.exp (W t) + 0) * (G i t + 0))) = Y := by
      simp only [add_zero, Y]
    have h1 := (hcont.tendsto 0).eventually_lt_const (h0.trans_lt hYθ)
    obtain ⟨η, hη, hη'⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
    exact ⟨η, hη', hη⟩
  obtain ⟨C, hC, hC'⟩ := exists_square_bound h.contW h.contT
  obtain ⟨ε, hε, hrate⟩ := exists_rate_error hθ (half_pos hX) (mul_nonneg (sq_nonneg K) hC)
  obtain ⟨MT, hMT, hMT'⟩ := exists_grid_bound h.contT
  obtain ⟨MF, hMF, hMF'⟩ := exists_grid_bound hF.cont
  let B := K * (2 * MT) + 2 * MF
  have hB : 0 ≤ B := by
    have := hF.nonneg
    positivity
  obtain ⟨κ, hκ, hcontr⟩ := h.exists_contracts
  let ε' := ε / (K * B + 1)
  have hKB : 0 ≤ K * B := mul_nonneg hF.nonneg hB
  have hε' : 0 < ε' := by positivity
  have hδ : Tendsto (fun n : ℕ => κ / (n + 1 : ℝ) ^ 2) atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
    have h2 := h1.const_mul κ
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h2
    exact h2.congr fun n => by rw [div_pow, one_pow, mul_one_div]
  have hvar := tendsto_variance h.contW hF.cont
  have hform := tendsto_form_bound h.contW hF.contG c η
  have hcomp := hform.eventually_lt (hvar.const_mul θ) hYη
  obtain ⟨n, h1, h2, h3, h4, h5⟩ := ((hcontr ε' hε').and ((hF.form_le h.contW h.pos hη).and
    (hcomp.and ((hvar.eventually_const_lt (half_lt_self hX)).and
      (hδ.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)))))).exists
  have hs := size_pos V n
  let δ := κ / (n + 1 : ℝ) ^ 2
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := h5.le
  have hδθ : δ * θ ≤ 1 := by nlinarith
  refine hrate δ hδ0 hδ1 hδθ fun m => ?_
  let Fc (u : V → Fin (n + 2)) := F (point n u) - center W F n
  let Tc (u : V → Fin (n + 2)) := T (point n u) - center W T n
  have hinc (x y : V → Fin (n + 2)) (hxy : x ≤ y) := hF.dominated _ (point_cube n x) _
    (point_cube n y) (point_mono n hxy)
  have hp : Monotone (K • Tc + Fc) := fun x y hxy => by
    have := (abs_le.mp (hinc x y hxy)).1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Tc, Fc]
    linarith
  have hm : Monotone (K • Tc - Fc) := fun x y hxy => by
    have := (abs_le.mp (hinc x y hxy)).2
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Tc, Fc]
    linarith
  have hbT (u : V → Fin (n + 2)) : |K * Tc u| ≤ K * (2 * MT) := by
    rw [abs_mul, abs_of_nonneg hF.nonneg]
    refine mul_le_mul_of_nonneg_left ?_ hF.nonneg
    have := abs_center_le (W := W) hMT' n
    exact (abs_sub _ _).trans (by linarith [hMT' _ (point_cube n u)])
  have hbF (u : V → Fin (n + 2)) : |Fc u| ≤ 2 * MF := by
    have := abs_center_le (W := W) hMF' n
    exact (abs_sub _ _).trans (by linarith [hMF' _ (point_cube n u)])
  have h6 := h1.iterate_self_le (F := Fc) (K := K) (B := B) (by linarith) (by positivity) hB
    hF.nonneg (center_pair W F n) hp hm
    (fun u => (abs_add_le _ _).trans (add_le_add (hbT u) (hbF u)))
    (fun u => (abs_sub _ _).trans (add_le_add (hbT u) (hbF u))) m
  have hfc : form (energy W n) c Fc Fc =
      form (energy W n) c (fun u => F (point n u)) (fun u => F (point n u)) := by
    simp only [form, Fc, sub_sub_sub_cancel_right]
  have h7 : (1 - δ * θ) * pair (weight W n) Fc Fc ≤
      pair (weight W n) (walk (energy W n) (fun i => κ * c i) Fc) Fc := by
    have h8 := pair_walk (energy W n) (fun i => κ * c i) Fc Fc
    rw [form_smul, hfc] at h8
    change pair (weight W n) _ Fc = pair (weight W n) Fc Fc - _ at h8
    rw [h8]
    have h9 : (n + 1 : ℝ) ^ 2 * form (energy W n) c (fun u => F (point n u))
        (fun u => F (point n u)) ≤ θ * pair (weight W n) Fc Fc := by
      refine h2.trans ?_
      rw [← mul_div_assoc] at h3
      exact ((div_lt_div_iff_of_pos_right hs).mp h3).le
    have h10 := mul_le_mul_of_nonneg_left h9 hδ0.le
    have h11 : δ * ((n + 1 : ℝ) ^ 2 * form (energy W n) c (fun u => F (point n u))
        (fun u => F (point n u))) = κ * form (energy W n) c (fun u => F (point n u))
          (fun u => F (point n u)) := by
      simp only [δ]
      field_simp
    rw [h11] at h10
    linarith
  have h8 := (h1.pow_le (sub_nonneg.mpr hδθ) h7 m).trans h6
  have h9 : X / 2 * size V n ≤ pair (weight W n) Fc Fc := by
    rw [lt_div_iff₀ hs] at h4
    exact h4.le
  have h10 := mul_le_mul_of_nonneg_left h9 (pow_nonneg (sub_nonneg.mpr hδθ) (2 * m))
  have h11 := mul_le_mul_of_nonneg_left (hC' n) hF.nonneg
  have h12 : 0 ≤ (1 - δ) ^ (2 * m) := pow_nonneg (by linarith) _
  have h13 : K * ((1 - δ) ^ (2 * m) * (K * pair (weight W n) Tc Tc) + ε' * size V n * B) ≤
      ((1 - δ) ^ (2 * m) * (K ^ 2 * C) + ε) * size V n := by
    have h14 : K * B * ε' ≤ ε := by
      simp only [ε']
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    have h15 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h11 h12) hF.nonneg
    have h16 := mul_le_mul_of_nonneg_right h14 hs.le
    change K * ((1 - δ) ^ (2 * m) * (K * pair (weight W n) Tc Tc)) ≤ _ at h15
    linarith
  refine le_of_mul_le_mul_right ?_ hs
  refine le_trans ?_ (h8.trans h13)
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local.Gap
end
