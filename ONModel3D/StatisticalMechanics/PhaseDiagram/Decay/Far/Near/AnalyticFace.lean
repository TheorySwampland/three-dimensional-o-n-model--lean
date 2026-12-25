module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Point.Kernel

/-! Green's identity on the cubic ring between two radii for the test function of
arrival/flux.md (1). The test function is almost zero near the origin, so the inner faces
are paid by the ratio of the radii without any flux, and the outer faces vanish with the
outer radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Near

open Finset
open Infrared (step)
open Radial (rad lap newton face current)
open Point (tilt)

variable {f g : Site → ℝ} {k : Fin 3} {n p r L : ℕ} {x y : Site}

/-- The sites of the larger box outside the smaller one. -/
def ring (r L : ℕ) : Finset Site := box L \ box r

theorem mem_ring : x ∈ ring r L ↔ r < rad x ∧ rad x ≤ L := by
  rw [ring, mem_sdiff, Radial.mem_box_iff, Radial.mem_box_iff, not_le, and_comm]

theorem green_ring (f g : Site → ℝ) (h : r ≤ L) :
    |∑ x ∈ ring r L, (lap f x * g x - f x * lap g x)| ≤
      ∑ k, ∑ x ∈ face k L, |current f g k x| + ∑ k, ∑ x ∈ face k r, |current f g k x| := by
  have hs : box r ⊆ box L := fun x hx => by
    rw [Radial.mem_box_iff] at hx ⊢
    exact hx.trans h
  rw [ring, sum_sdiff_eq_sub hs]
  exact (abs_sub _ _).trans (add_le_add (Radial.green_box f g L) (Radial.green_box f g r))

theorem face_rad (hx : x ∈ face k r) : r ≤ rad x ∧ rad x ≤ r + 1 := by
  obtain ⟨h1, h2⟩ := mem_filter.mp hx
  have h3 := Radial.natAbs_le_rad x k
  exact ⟨by omega, Radial.mem_box_iff.mp h1⟩

theorem face_sum (hr : 1 ≤ r) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ k, ∀ x ∈ face k r, |current f g k x| ≤ c) :
    ∑ k, ∑ x ∈ face k r, |current f g k x| ≤ 150 * r ^ 2 * c := by
  have h1 (k : Fin 3) : ∑ x ∈ face k r, |current f g k x| ≤ 50 * r ^ 2 * c := by
    refine (sum_le_card_nsmul _ _ _ (h k)).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hc
    have h2 : ((face k r).card : ℝ) ≤ 2 * (2 * r + 3) ^ 2 := by
      exact_mod_cast Radial.card_face k r
    have h3 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith
  refine (sum_le_sum fun k _ => h1 k).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem current_le (f g : Site → ℝ) (k : Fin 3) (x : Site) : |current f g k x| ≤
    |f x| * |g (x + step k) - g x| + |f (x + step k) - f x| * |g x| := by
  rw [← abs_mul, ← abs_mul, current,
    show f x * g (x + step k) - f (x + step k) * g x =
      f x * (g (x + step k) - g x) - (f (x + step k) - f x) * g x by ring]
  exact abs_sub _ _

/-- The slope of the test function where the cutoff is constant. -/
theorem tilt_step (h : Ratio.Far.half n (x + step k) = Ratio.Far.half n x) :
    |tilt n y (x + step k) - tilt n y x| ≤ 32 / (1 + rad (x - y) : ℝ) ^ 2 := by
  rw [tilt, tilt, h, sub_sub_sub_cancel_right, add_sub_right_comm]
  exact Radial.newton_add_step (x - y) k

theorem rad_split (x y : Site) : rad x ≤ rad (x - y) + rad y ∧ rad y ≤ rad (x - y) + rad x := by
  have h1 := Radial.rad_add_le (x - y) y
  have h2 := Radial.rad_add_le (y - x) x
  rw [sub_add_cancel] at h1 h2
  rw [← Radial.rad_neg (y - x), neg_sub] at h2
  exact ⟨h1, h2⟩

/-- The faces of the inner box. -/
theorem face_inner (hr : 1 ≤ r) (h1 : 4 * r ≤ rad y) (h2 : 8 * r ≤ 2 ^ n)
    (hg : ∀ x, r ≤ rad x → |g x| ≤ 1 / rad x)
    (hs : ∀ x k, r ≤ rad x → |g (x + step k) - g x| ≤ 1 / (rad x : ℝ) ^ 2) :
    ∑ k, ∑ x ∈ face k r, |current (tilt n y) g k x| ≤ 134400 * r / (rad y : ℝ) ^ 2 := by
  have hr0 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hy : 0 < (rad y : ℝ) := by exact_mod_cast (by omega : 0 < rad y)
  refine (face_sum hr (c := 896 / (r * (rad y : ℝ) ^ 2)) (by positivity) fun k x hx => ?_).trans_eq
    (by field_simp; norm_num)
  obtain ⟨h3, h4⟩ := face_rad hx
  have h5 := Radial.rad_add_step_le x k
  have h6 := (rad_split x y).2
  have h3' : (r : ℝ) ≤ rad x := by exact_mod_cast h3
  have h4' : (rad x : ℝ) ≤ 2 * r := by exact_mod_cast (by omega : rad x ≤ 2 * r)
  have h7 : (rad y : ℝ) ≤ 2 * (1 + rad (x - y)) := by
    exact_mod_cast (by omega : rad y ≤ 2 * (1 + rad (x - y)))
  have e1 : |tilt n y x| ≤ 768 * r / (rad y : ℝ) ^ 2 := by
    refine (Point.tilt_near (by omega) (by omega)).trans ?_
    exact div_le_div₀ (by positivity) (by linarith) (by positivity)
      (pow_le_pow_left₀ hy.le (by linarith) 2)
  have e2 : |g (x + step k) - g x| ≤ 1 / (r : ℝ) ^ 2 :=
    (hs x k h3).trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) h3' 2))
  have e3 : |tilt n y (x + step k) - tilt n y x| ≤ 128 / (rad y : ℝ) ^ 2 := by
    refine (tilt_step ?_).trans ?_
    · rw [Ratio.Far.half_one (by omega), Ratio.Far.half_one (by omega)]
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_le_pow_left₀ hy.le h7 2]
  have e4 : |g x| ≤ 1 / (r : ℝ) :=
    (hg x h3).trans (one_div_le_one_div_of_le (by positivity) h3')
  refine (current_le _ _ _ _).trans ((add_le_add
    (mul_le_mul e1 e2 (abs_nonneg _) (by positivity))
    (mul_le_mul e3 e4 (abs_nonneg _) (by positivity))).trans_eq ?_)
  field_simp
  norm_num

/-- The faces of the outer box. -/
theorem face_outer (h0 : r ≤ L) (h1 : 2 * rad y ≤ L) (h2 : 2 ^ (n + 1) + 1 ≤ L)
    (hg : ∀ x, r ≤ rad x → |g x| ≤ 1 / rad x)
    (hs : ∀ x k, r ≤ rad x → |g (x + step k) - g x| ≤ 1 / (rad x : ℝ) ^ 2) :
    ∑ k, ∑ x ∈ face k L, |current (tilt n y) g k x| ≤ 19800 / L := by
  have hL : 1 ≤ L := (Nat.le_add_left 1 _).trans h2
  have hL0 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  refine (face_sum hL (c := 132 / (L : ℝ) ^ 3) (by positivity) fun k x hx => ?_).trans_eq
    (by field_simp; norm_num)
  obtain ⟨h3, -⟩ := face_rad hx
  have h5 := Radial.rad_le_add_step x k
  have h6 := (rad_split x y).1
  have h3' : (L : ℝ) ≤ rad x := by exact_mod_cast h3
  have h7 : (L : ℝ) ≤ 2 * (1 + rad (x - y)) := by
    exact_mod_cast (by omega : L ≤ 2 * (1 + rad (x - y)))
  have e1 : |tilt n y x| ≤ 4 / L := by
    rw [Point.tilt_out (by omega), abs_of_pos (Radial.newton_pos _)]
    refine (Radial.newton_le _).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have e2 : |g (x + step k) - g x| ≤ 1 / (L : ℝ) ^ 2 :=
    (hs x k (h0.trans h3)).trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) h3' 2))
  have e3 : |tilt n y (x + step k) - tilt n y x| ≤ 128 / (L : ℝ) ^ 2 := by
    refine (tilt_step ?_).trans ?_
    · rw [Ratio.Far.half_far (by omega), Ratio.Far.half_far (by omega)]
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_le_pow_left₀ (by positivity) h7 2]
  have e4 : |g x| ≤ 1 / (L : ℝ) :=
    (hg x (h0.trans h3)).trans (one_div_le_one_div_of_le (by positivity) h3')
  refine (current_le _ _ _ _).trans ((add_le_add
    (mul_le_mul e1 e2 (abs_nonneg _) (by positivity))
    (mul_le_mul e3 e4 (abs_nonneg _) (by positivity))).trans_eq ?_)
  field_simp
  norm_num

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Near
end
