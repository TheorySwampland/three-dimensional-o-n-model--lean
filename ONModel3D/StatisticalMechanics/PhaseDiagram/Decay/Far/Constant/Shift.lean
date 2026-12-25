module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Window
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Far.Cutoff

/-! A small translation changes a Laplace window by its relative length, from the third
derivatives of the profile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant

open Finset
open Ratio (wave bump cutoff_eq)
open QFTInfra.Foundation (Point)
open scoped SchwartzMap

/-- The second difference of a vector-valued test function. -/
theorem second_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (F : 𝓢(Point 2, V)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ h x : Point 2, ‖F x - (2:ℝ) • F (x - h) + F (x - h - h)‖ ≤ K * ‖h‖ ^ 2 := by
  let F1 := SchwartzMap.fderivCLM ℝ (Point 2) V F
  let F2 := SchwartzMap.fderivCLM ℝ (Point 2) (Point 2 →L[ℝ] V) F1
  let K := SchwartzMap.seminorm ℝ 0 0 F2
  refine ⟨K, apply_nonneg _ _, fun h x => ?_⟩
  have h1 (y : Point 2) : ‖F1 y - F1 (y - h)‖ ≤ K * ‖h‖ := by
    have hm := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := F1)
      (C := K) (fun z _ => F1.differentiableAt) (fun z _ => SchwartzMap.norm_le_seminorm ℝ F2 z)
      (Set.mem_univ (y - h)) (Set.mem_univ y)
    rwa [sub_sub_cancel] at hm
  have hd (y : Point 2) : DifferentiableAt ℝ (fun y => F (y - h)) y :=
    F.differentiableAt.comp y (differentiableAt_id.sub_const h)
  have hm := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := fun y => F y - F (y - h)) (C := K * ‖h‖)
    (fun y _ => F.differentiableAt.sub (hd y)) (fun y _ => by
      have e : fderiv ℝ (fun y => F y - F (y - h)) y = F1 y - F1 (y - h) := by
        rw [fderiv_fun_sub F.differentiableAt (hd y), fderiv_comp_sub]
        rfl
      rw [e]
      exact h1 y) (Set.mem_univ (x - h)) (Set.mem_univ x)
  rw [sub_sub_cancel] at hm
  refine (le_of_eq ?_).trans (hm.trans_eq (by ring))
  congr 1
  rw [two_smul]; abel

/-- The change of a second difference under a translation. -/
theorem third_le (f : 𝓢(Point 2, ℝ)) : ∃ K : ℝ, 0 ≤ K ∧ ∀ h v x : Point 2,
    |(f (x + v) - 2 * f (x + v - h) + f (x + v - h - h)) - (f x - 2 * f (x - h) + f (x - h - h))| ≤
      K * ‖h‖ ^ 2 * ‖v‖ := by
  let F := SchwartzMap.fderivCLM ℝ (Point 2) ℝ f
  obtain ⟨K, hK, hb⟩ := second_le F
  refine ⟨K, hK, fun h v x => ?_⟩
  have hd (c y : Point 2) : HasFDerivAt (fun y => f (y - c)) (F (y - c)) y := by
    have h1 : DifferentiableAt ℝ (fun y => f (y - c)) y :=
      f.differentiableAt.comp y (differentiableAt_id.sub_const c)
    have h2 := h1.hasFDerivAt
    rw [fderiv_comp_sub] at h2
    exact h2
  have hG (y : Point 2) : HasFDerivAt (fun y => f y - 2 * f (y - h) + f (y - h - h))
      (F y - (2:ℝ) • F (y - h) + F (y - h - h)) y := by
    have h1 := (f.differentiableAt (x := y)).hasFDerivAt
    have h2 := (hd h y).const_mul 2
    have h3 := hd (h + h) y
    simp only [← sub_sub] at h3
    exact (h1.sub h2).add h3
  have hm := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
    (f := fun y => f y - 2 * f (y - h) + f (y - h - h)) (C := K * ‖h‖ ^ 2)
    (fun y _ => (hG y).hasFDerivWithinAt) (fun y _ => hb h y) (Set.mem_univ x) (Set.mem_univ (x + v))
  rwa [add_sub_cancel_left, Real.norm_eq_abs] at hm

/-- The change of a Laplace window under a translation. -/
theorem wave_shift : ∃ K : ℝ, 0 ≤ K ∧ ∀ (l : ℕ) (x v : Site),
    |wave l (x + v) - wave l x| ≤ K * ‖v‖ / 8 ^ l := by
  obtain ⟨K, hK, hb⟩ := third_le bump
  refine ⟨3 * K, by positivity, fun l x v => ?_⟩
  have h2 : (0:ℝ) < 2 ^ l := by positivity
  let y : Point 2 := fun k => (x k : ℝ) / 2 ^ l
  let u : Point 2 := fun k => (v k : ℝ) / 2 ^ l
  let h (k : Fin 3) : Point 2 := Pi.single k ((2 ^ l)⁻¹)
  have hu : ‖u‖ ≤ ‖v‖ / 2 ^ l := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_
    simp only [u]
    rw [norm_div, Real.norm_of_nonneg h2.le]
    refine div_le_div_of_nonneg_right ?_ h2.le
    have := norm_le_pi_norm v k
    rwa [Int.norm_eq_abs] at this
  have hh (k : Fin 3) : ‖h k‖ ^ 2 = ((4:ℝ) ^ l)⁻¹ := by
    simp only [h]
    rw [Pi.norm_single, Real.norm_of_nonneg (by positivity), inv_pow, ← pow_mul, mul_comm, pow_mul]
    norm_num
  have hl (z : Site) (t : Point 2) (ht : (fun k => (z k : ℝ) / 2 ^ l) = t) : wave l z =
      -∑ k, (bump (t + h k) - 2 * bump (t + h k - h k) + bump (t + h k - h k - h k)) := by
    rw [Ratio.Far.wave_apply, Radial.lap, ← sum_neg_distrib]
    refine sum_congr rfl fun k _ => ?_
    have e1 : (fun m => ((z + Infrared.step k) m : ℝ) / 2 ^ l) = t + h k := by
      rw [← ht]; ext m
      by_cases hm : m = k
      · subst m; simp [h, Infrared.step, add_div]
      · simp [h, Infrared.step, hm]
    have e2 : (fun m => ((z - Infrared.step k) m : ℝ) / 2 ^ l) = t + h k - h k - h k := by
      rw [← ht]; ext m
      by_cases hm : m = k
      · subst m; simp [h, Infrared.step, sub_div]
      · simp [h, Infrared.step, hm]
    have e3 (z : Site) : Ratio.Far.half l z = bump fun k => (z k : ℝ) / 2 ^ l := cutoff_eq l z
    rw [e3, e3, e3, e1, e2, ht, add_sub_cancel_right]
    ring
  rw [hl (x + v) (y + u) (by ext k; simp [y, u, add_div]), hl x y rfl, neg_sub_neg, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _k : Fin 3, K * ((4:ℝ) ^ l)⁻¹ * (‖v‖ / 2 ^ l) := by
        refine sum_le_sum fun k _ => ?_
        have h3 := hb (h k) u (y + h k)
        rw [hh, show y + h k + u = y + u + h k by abel] at h3
        rw [abs_sub_comm]
        exact h3.trans (mul_le_mul_of_nonneg_left hu (by positivity))
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
          show (8:ℝ) ^ l = 4 ^ l * 2 ^ l by rw [← mul_pow]; norm_num]
        push_cast; field_simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant
end
