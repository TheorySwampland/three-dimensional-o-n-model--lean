module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Moment
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Excess
public import Mathlib.Analysis.Calculus.MeanValue

/-! The lattice Laplacian of the smooth cutoff is of the order of the inverse
square of its radius, summable/loss.md (3), and the Laplace window `wave j` is
this function on all sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Far

open Radial (cutoff square lap rad)

/-- A function with a Lipschitz derivative is linear up to a quadratic error. -/
theorem taylor {f f' : ℝ → ℝ} {K : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hK : ∀ x y, |f' x - f' y| ≤ K * |x - y|) (t h : ℝ) :
    |f (t + h) - f t - f' t * h| ≤ K * h ^ 2 := by
  have hK0 : 0 ≤ K := by
    have := (abs_nonneg _).trans (hK 1 0)
    simpa using this
  have hg (s : ℝ) : HasDerivAt (fun s => f s - f' t * s) (f' s - f' t) s := by
    simpa using (hf s).fun_sub ((hasDerivAt_id s).const_mul (f' t))
  have := (convex_uIcc t (t + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => f s - f' t * s) (C := K * |h|) (fun s _ => (hg s).hasDerivWithinAt)
    (fun s hs => by
      rw [Real.norm_eq_abs]
      refine (hK s t).trans (mul_le_mul_of_nonneg_left ?_ hK0)
      have := Set.abs_sub_left_of_mem_uIcc hs
      simpa using this) Set.left_mem_uIcc Set.right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
  calc _ = |f (t + h) - f' t * (t + h) - (f t - f' t * t)| := by congr 1; ring
    _ ≤ K * |h| * |t + h - t| := this
    _ = _ := by rw [add_sub_cancel_left, mul_assoc, ← sq, sq_abs]

/-- The derivative of the smooth transition is bounded and Lipschitz. -/
theorem transition_bound : ∃ K : ℝ, 0 ≤ K ∧ (∀ x, |deriv Real.smoothTransition x| ≤ K) ∧
    ∀ x y, |deriv Real.smoothTransition x - deriv Real.smoothTransition y| ≤ K * |x - y| := by
  have hs : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff
  have hd : ContDiff ℝ 1 (deriv Real.smoothTransition) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp (by exact_mod_cast hs)).2.2
  have hc : HasCompactSupport (deriv Real.smoothTransition) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (0:ℝ)) (b := 1)) fun x hx => ?_
    rcases lt_or_ge x 0 with h | h
    · have : Real.smoothTransition =ᶠ[nhds x] fun _ => 0 :=
        Filter.eventuallyEq_of_mem (Iio_mem_nhds h) fun y hy =>
          Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
      rw [this.deriv_eq, deriv_const]
    · have h1 : 1 < x := by
        by_contra h1
        exact hx ⟨h, not_lt.mp h1⟩
      have : Real.smoothTransition =ᶠ[nhds x] fun _ => 1 :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds h1) fun y hy =>
          Real.smoothTransition.one_of_one_le (le_of_lt hy)
      rw [this.deriv_eq, deriv_const]
  obtain ⟨A, hA⟩ := hd.continuous.bounded_above_of_compact_support hc
  obtain ⟨L, hL⟩ := hd.lipschitzWith_of_hasCompactSupport hc (by norm_num)
  refine ⟨max A L, (NNReal.coe_nonneg L).trans (le_max_right _ _), fun x => (hA x).trans
    (le_max_left _ _), fun x y => ?_⟩
  have := hL.dist_le_mul x y
  rw [Real.dist_eq, Real.dist_eq] at this
  exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))

theorem cutoff_far {R : ℝ} (hR : 0 < R) {x : Site} (hx : 2 * R ≤ rad x) : cutoff R x = 0 := by
  refine Radial.cutoff_zero hR ?_
  nlinarith [Radial.rad_sq_le_square x]

/-- Second differences of the cutoff. -/
theorem lap_cutoff : ∃ K : ℝ, 0 ≤ K ∧ ∀ (R : ℝ) (x : Site), 1 ≤ R →
    |lap (cutoff R) x| ≤ K / R ^ 2 := by
  obtain ⟨K, hK, h1, h2⟩ := transition_bound
  refine ⟨3 * (K + 2 * K * 100), by positivity, fun R x hR => ?_⟩
  have hR0 : 0 < R := by linarith
  have hd (x : ℝ) : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition x) x :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) x).hasDerivAt
  have hk (k : Fin 3) : |(cutoff R x - cutoff R (x + Infrared.step k)) +
      (cutoff R x - cutoff R (x - Infrared.step k))| ≤ (K + 2 * K * 100) / R ^ 2 := by
    rcases le_or_gt (4 * R) (rad x) with hx | hx
    · have hp := Radial.rad_le_add_step x k
      have hm := Radial.rad_le_sub_step x k
      have hp' : (rad x : ℝ) ≤ rad (x + Infrared.step k) + 1 := by exact_mod_cast hp
      have hm' : (rad x : ℝ) ≤ rad (x - Infrared.step k) + 1 := by exact_mod_cast hm
      rw [cutoff_far hR0 (by linarith), cutoff_far hR0 (by linarith), cutoff_far hR0 (by linarith)]
      simp only [sub_self, add_zero, abs_zero]
      positivity
    · have hxk := abs_le.mp ((Radial.abs_le_rad x k).trans hx.le)
      set t := (4 - square x / R ^ 2) / 3
      set p := -(2 * (x k : ℝ) + 1) / (3 * R ^ 2)
      set m := (2 * (x k : ℝ) - 1) / (3 * R ^ 2)
      have hp : cutoff R (x + Infrared.step k) = Real.smoothTransition (t + p) := by
        rw [cutoff, Radial.square_add_step]; congr 1; simp only [t, p]; field_simp; ring
      have hm : cutoff R (x - Infrared.step k) = Real.smoothTransition (t + m) := by
        rw [cutoff, Radial.square_sub_step]; congr 1; simp only [t, m]; field_simp; ring
      have ep := taylor hd h2 t p
      have em := taylor hd h2 t m
      have h0 : |deriv Real.smoothTransition t * (p + m)| ≤ K * (1 / R ^ 2) := by
        rw [abs_mul]
        refine mul_le_mul (h1 t) ?_ (abs_nonneg _) hK
        rw [show p + m = -(2 / 3) * (1 / R ^ 2) by simp only [p, m]; field_simp; ring, abs_mul,
          abs_of_nonneg (by positivity : (0:ℝ) ≤ 1 / R ^ 2)]
        norm_num
        nlinarith [inv_nonneg.mpr (sq_nonneg R)]
      have hsq (y : ℝ) (hy : |y| ≤ 9 * R) : (y / (3 * R ^ 2)) ^ 2 ≤ 100 * (1 / R ^ 2) := by
        rw [div_pow, div_le_iff₀ (by positivity)]
        have : y ^ 2 ≤ (9 * R) ^ 2 := sq_le_sq' (by linarith [abs_le.mp hy]) (abs_le.mp hy).2
        have he : 100 * (1 / R ^ 2) * (3 * R ^ 2) ^ 2 = 900 * R ^ 2 := by field_simp; ring
        rw [he]
        nlinarith
      have hp2 : p ^ 2 ≤ 100 * (1 / R ^ 2) := hsq _ (abs_le.mpr ⟨by linarith, by linarith⟩)
      have hm2 : m ^ 2 ≤ 100 * (1 / R ^ 2) := hsq _ (abs_le.mpr ⟨by linarith, by linarith⟩)
      have hp3 := mul_le_mul_of_nonneg_left hp2 hK
      have hm3 := mul_le_mul_of_nonneg_left hm2 hK
      rw [hp, hm, show cutoff R x = Real.smoothTransition t from rfl]
      rw [show (K + 2 * K * 100) / R ^ 2 = K * (1 / R ^ 2) + K * (100 * (1 / R ^ 2)) +
        K * (100 * (1 / R ^ 2)) by ring]
      rw [abs_le] at h0 ep em ⊢
      constructor <;> linarith
  rw [lap]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => hk k).trans ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_assoc]
  norm_num

/-- The half cutoff whose Laplacian is the window. -/
def half (j : ℕ) (x : Site) : ℝ := cutoff (2 ^ j) x / 2

theorem half_far {j : ℕ} {x : Site} (hx : 2 ^ (j + 1) ≤ rad x) : half j x = 0 := by
  have : (2:ℝ) ^ (j + 1) ≤ rad x := by exact_mod_cast hx
  rw [half, cutoff_far (by positivity) (by rw [pow_succ] at this; linarith), zero_div]

theorem lap_half (j : ℕ) (x : Site) : lap (half j) x = lap (cutoff (2 ^ j)) x / 2 := by
  simp only [lap, half, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem lap_half_far {j : ℕ} {x : Site} (hx : 2 ^ (j + 1) + 1 ≤ rad x) : lap (half j) x = 0 := by
  refine Finset.sum_eq_zero fun k _ => ?_
  have h1 := Radial.rad_le_add_step x k
  have h2 := Radial.rad_le_sub_step x k
  rw [half_far (by omega), half_far (by omega), half_far (by omega)]
  norm_num

/-- The Laplacian vanishes where the cutoff is constant. -/
theorem lap_half_near {j : ℕ} {x : Site} (hx : 2 * (rad x + 1) ≤ 2 ^ j) : lap (half j) x = 0 := by
  have h (y : Site) (hy : rad y ≤ rad x + 1) : half j y = 1 / 2 := by
    have h1 : 2 * (rad y : ℝ) ≤ 2 ^ j := by exact_mod_cast (by omega : 2 * rad y ≤ 2 ^ j)
    rw [half, Radial.cutoff_one (by positivity)]
    nlinarith [Radial.square_le y, Nat.cast_nonneg (α := ℝ) (rad y)]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [h x (by omega), h _ (Radial.rad_add_step_le x k), h _ (Radial.rad_sub_step_le x k)]
  norm_num

theorem wave_apply (j : ℕ) (x : Site) : wave j x = lap (half j) x := by
  classical
  rw [wave, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with hx
  · rfl
  · rw [Radial.mem_box_iff] at hx
    refine (lap_half_far ?_).symm
    have : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by ring
    have := Nat.one_le_two_pow (n := j + 1)
    omega

theorem wave_support (j : ℕ) : (wave j).support ⊆ box (2 ^ (j + 2)) := by
  intro x hx
  rw [Finsupp.mem_support_iff, wave_apply] at hx
  rw [Radial.mem_box_iff]
  by_contra h
  refine hx (lap_half_far ?_)
  have : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by ring
  have := Nat.one_le_two_pow (n := j + 1)
  omega

theorem wave_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ (j : ℕ) (x : Site), |wave j x| ≤ K / 4 ^ j := by
  obtain ⟨K, hK, h⟩ := lap_cutoff
  refine ⟨K, hK, fun j x => ?_⟩
  have h1 := h (2 ^ j) x (one_le_pow₀ (by norm_num))
  rw [← pow_mul, mul_comm j, pow_mul] at h1
  norm_num at h1
  rw [wave_apply, lap_half, abs_div, abs_two]
  linarith [abs_nonneg (lap (cutoff (2 ^ j)) x)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Far
end
