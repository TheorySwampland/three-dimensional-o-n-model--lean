module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Far.Cutoff
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Window
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.ScalarSource

/-! The smooth partition of one Laplace window by the six directions of the axes,
non-gaussianity/arrival/side.md, covering of the whole annulus. Every piece is a fixed
smooth function of compact support, scaled by `2 ^ l`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Sector

open Finset
open Duration (Window)
open Infrared (scalarLaplace)
open Radial (rad lap)
open Ratio (profile step)
open QuantumFieldTheory.SpinField.OrderedPhase.Flat (curvature curvature_nonneg
  second_difference_le)
open QFTInfra.Foundation (Point)

/-- The axis of a direction. -/
def side : Fin 6 → Fin 3 := ![0, 1, 2, 0, 1, 2]

/-- The orientation of a direction. -/
def sign : Fin 6 → ℤ := ![1, 1, 1, -1, -1, -1]

theorem sign_or : ∀ s, sign s = 1 ∨ sign s = -1 := by decide

theorem sign_mul : ∀ s, sign s * sign s = 1 := by decide

/-- One where the coordinate in the direction `s` is at least one half. -/
def slope (s : Fin 6) (y : Point 2) : ℝ := Real.smoothTransition (4 * (sign s * y (side s)) - 1)

/-- The difference of two consecutive cutoffs at unit scale. -/
def annulus (y : Point 2) : ℝ := profile ((2:ℝ)⁻¹ • y) - profile y

/-- The part of the annulus in the direction `s`. -/
def part (s : Fin 6) (y : Point 2) : ℝ :=
  annulus y * (slope s y * ∏ t with t < s, (1 - slope t y))

theorem annulus_near {y : Point 2} (h : ∑ k, y k ^ 2 ≤ 1) : annulus y = 0 := by
  have h2 : ∑ k, ((2:ℝ)⁻¹ • y) k ^ 2 = (∑ k, y k ^ 2) / 4 := by
    rw [sum_div]
    exact sum_congr rfl fun k _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
  have h0 : 0 ≤ ∑ k, y k ^ 2 := sum_nonneg fun k _ => sq_nonneg _
  rw [annulus, profile, profile, h2, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), sub_self]

theorem annulus_far {y : Point 2} (h : 16 ≤ ∑ k, y k ^ 2) : annulus y = 0 := by
  have h2 : ∑ k, ((2:ℝ)⁻¹ • y) k ^ 2 = (∑ k, y k ^ 2) / 4 := by
    rw [sum_div]
    exact sum_congr rfl fun k _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
  rw [annulus, profile, profile, h2, Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]

/-- Some direction is large on the annulus. -/
theorem annulus_cover (y : Point 2) : annulus y * ∏ t, (1 - slope t y) = 0 := by
  rcases le_or_gt (∑ k, y k ^ 2) 1 with h | h
  · rw [annulus_near h, zero_mul]
  · have hs : ∃ s : Fin 6, 1 ≤ 4 * (sign s * y (side s)) - 1 := by
      by_contra hs
      push Not at hs
      have hk (k : Fin 3) (a b : Fin 6) (ha : side a = k) (hb : side b = k) (ha1 : sign a = 1)
          (hb1 : sign b = -1) : y k ^ 2 ≤ 1 / 4 := by
        have h1 := hs a
        have h2 := hs b
        rw [ha, ha1] at h1
        rw [hb, hb1] at h2
        push_cast at h1 h2
        nlinarith
      have h0 := hk 0 0 3 rfl rfl rfl rfl
      have h1 := hk 1 1 4 rfl rfl rfl rfl
      have h2 := hk 2 2 5 rfl rfl rfl rfl
      have h3 := Fin.sum_univ_three fun k => y k ^ 2
      change ∑ k, y k ^ 2 = _ at h3
      linarith
    obtain ⟨s, hs⟩ := hs
    rw [prod_eq_zero (mem_univ s) (by rw [slope, Real.smoothTransition.one_of_one_le hs, sub_self]),
      mul_zero]

theorem sum_part (y : Point 2) : ∑ s, part s y = annulus y := by
  have h := annulus_cover y
  rw [prod_one_sub_ordered, mul_sub, mul_one, mul_sum] at h
  exact (sub_eq_zero.mp h).symm

theorem part_compact (s : Fin 6) : HasCompactSupport (part s) :=
  HasCompactSupport.mul_right
    ((Ratio.profile_compact.comp_smul (inv_ne_zero two_ne_zero)).sub Ratio.profile_compact)

theorem slope_smooth (s : Fin 6) : ContDiff ℝ (⊤ : ℕ∞) (slope s) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem part_smooth (s : Fin 6) : ContDiff ℝ (⊤ : ℕ∞) (part s) :=
  ((Ratio.profile_smooth.comp (contDiff_const_smul _)).sub Ratio.profile_smooth).mul
    ((slope_smooth s).mul (contDiff_prod fun t _ => contDiff_const.sub (slope_smooth t)))

/-- The part as a test function. -/
def test (s : Fin 6) : SchwartzMap (Point 2) ℝ := (part_compact s).toSchwartzMap (part_smooth s)

theorem test_apply (s : Fin 6) (y : Point 2) : test s y = part s y := rfl

/-- A site in units of `2 ^ l`. -/
def scale (l : ℕ) (x : Site) : Point 2 := fun k => (x k : ℝ) / 2 ^ l

/-- The lattice Laplacian of a scaled test function has the size of a second derivative. -/
theorem abs_lap_le (f : SchwartzMap (Point 2) ℝ) (l : ℕ) (x : Site) :
    |lap (fun y => f (scale l y)) x| ≤ 3 * curvature f / 4 ^ l := by
  rw [lap]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm (k : Fin 3) : |(f (scale l x) - f (scale l (x + Infrared.step k))) +
      (f (scale l x) - f (scale l (x - Infrared.step k)))| ≤ curvature f / 4 ^ l := by
    set h : Point 2 := Pi.single k ((2 ^ l)⁻¹)
    have h1 : scale l (x + Infrared.step k) = scale l x + h := by
      ext m
      by_cases hm : m = k
      · subst m; simp [scale, h, Infrared.step, add_div]
      · simp [scale, h, Infrared.step, hm]
    have h2 : scale l (x - Infrared.step k) = scale l x + h - h - h := by
      ext m
      by_cases hm : m = k
      · subst m; simp [scale, h, Infrared.step, sub_div]
      · simp [scale, h, Infrared.step, hm]
    have h3 := second_difference_le f h (scale l x + h)
    have h4 : ‖h‖ ^ 2 = ((4:ℝ) ^ l)⁻¹ := by
      rw [Pi.norm_single, Real.norm_of_nonneg (by positivity), inv_pow, ← pow_mul, mul_comm,
        pow_mul]
      norm_num
    rw [h4] at h3
    rw [h1, h2, div_eq_mul_inv]
    rw [add_sub_cancel_right] at h3 ⊢
    refine (le_of_eq ?_).trans h3
    rw [← abs_neg]
    congr 1
    ring
  refine (sum_le_sum fun k _ => hterm k).trans ?_
  simp [mul_div_assoc]

theorem part_ne {l : ℕ} {s : Fin 6} {x : Site} (hx : part s (scale l x) ≠ 0) :
    2 ^ l ≤ 4 * (sign s * x (side s)) ∧ rad x ≤ 4 * 2 ^ l := by
  have h2 : (0:ℝ) < 2 ^ l := by positivity
  rw [part, mul_ne_zero_iff, mul_ne_zero_iff] at hx
  constructor
  · by_contra h
    refine hx.2.1 (Real.smoothTransition.zero_of_nonpos ?_)
    have h0 : 4 * ((sign s : ℝ) * x (side s)) ≤ 2 ^ l := by exact_mod_cast (not_le.mp h).le
    have h1 : 4 * ((sign s : ℝ) * scale l x (side s)) = 4 * (sign s * x (side s)) / 2 ^ l := by
      rw [scale]; ring
    rw [h1, sub_nonpos, div_le_one h2]
    exact h0
  · by_contra h
    refine hx.1 (annulus_far ?_)
    have h0 : (4:ℝ) * 2 ^ l ≤ rad x := by exact_mod_cast (not_le.mp h).le
    have h1 : ∑ k, scale l x k ^ 2 = Radial.square x / (2 ^ l) ^ 2 := by
      rw [Radial.square, sum_div]
      exact sum_congr rfl fun k _ => by rw [scale, div_pow]
    rw [h1, le_div_iff₀ (by positivity)]
    nlinarith [Radial.rad_sq_le_square x]

/-- The piece of the annulus of radius `2 ^ l` in the direction `s`. -/
def piece (l : ℕ) (s : Fin 6) : Window :=
  Finsupp.onFinset (box (2 ^ (l + 2))) (fun x => part s (scale l x)) fun x hx => by
    rw [Radial.mem_box_iff, pow_add, mul_comm]
    exact (part_ne hx).2

theorem piece_apply (l : ℕ) (s : Fin 6) (x : Site) : piece l s x = part s (scale l x) := rfl

theorem piece_support {l : ℕ} {s : Fin 6} {x : Site} (hx : x ∈ (piece l s).support) :
    2 ^ l ≤ 4 * (sign s * x (side s)) ∧ rad x ≤ 4 * 2 ^ l :=
  part_ne (Finsupp.mem_support_iff.mp hx)

/-- The pieces and their Laplacians are bounded uniformly in the scale. -/
theorem piece_bound : ∃ K : ℝ, ∀ (l : ℕ) (s : Fin 6) (x : Site), |piece l s x| ≤ K ∧
    |scalarLaplace (piece l s) x| ≤ K / 4 ^ l := by
  let A (s : Fin 6) : ℝ := SchwartzMap.seminorm ℝ 0 0 (test s) + 3 * curvature (test s)
  have h0 (s : Fin 6) : 0 ≤ SchwartzMap.seminorm ℝ 0 0 (test s) := apply_nonneg _ _
  have h1 (s : Fin 6) := curvature_nonneg (test s)
  have hA (s : Fin 6) : A s ≤ ∑ t, A t :=
    single_le_sum (f := A) (fun t _ => by have := h0 t; have := h1 t; positivity) (mem_univ s)
  refine ⟨∑ t, A t, fun l s x => ⟨?_, ?_⟩⟩
  · refine (SchwartzMap.norm_le_seminorm ℝ (test s) (scale l x)).trans (le_trans ?_ (hA s))
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (h1 s))
  · refine (abs_lap_le (test s) l x).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact (le_add_of_nonneg_left (h0 s)).trans (hA s)

theorem annulus_scale (l : ℕ) (x : Site) :
    annulus (scale l x) = Ratio.Far.half (l + 1) x - Ratio.Far.half l x := by
  rw [Ratio.Far.half, Ratio.Far.half, Ratio.cutoff_eq, Ratio.cutoff_eq, Ratio.bump_apply,
    Ratio.bump_apply, annulus]
  congr 2
  ext k
  rw [Pi.smul_apply, scale, smul_eq_mul, pow_succ]
  field_simp

/-- One step is the sum of the Laplacians of the pieces. -/
theorem step_eq (l : ℕ) : step l = ∑ s, scalarLaplace (piece l s) := by
  ext x
  have h1 : (∑ s, scalarLaplace (piece l s)) x =
      lap (fun y => Ratio.Far.half (l + 1) y - Ratio.Far.half l y) x := by
    simp only [← annulus_scale, ← sum_part, Finsupp.finsetSum_apply,
      Infrared.scalarLaplace_apply, lap, ← sum_sub_distrib, ← sum_add_distrib, piece_apply]
    exact sum_comm
  rw [h1, step, Finsupp.sub_apply, Ratio.Far.wave_apply, Ratio.Far.wave_apply]
  simp only [lap, ← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Sector
end
