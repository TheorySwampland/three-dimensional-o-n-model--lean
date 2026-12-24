module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

/-! The choice of the scales for a small imaginary angle `t`,
uniform-phase-diagram/center/enlarge.md, lines 26–50. All errors are positive
powers of `t` when the exponent of the side length is below `2/567`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle

open Filter
open scoped Topology

/-- The exponents of the side length and of the small losses. -/
structure Admissible (p ε : ℝ) : Prop where
  pos : 0 < ε
  side : 2 * ε ≤ p
  gap : 4 * ε ≤ 1/126 - 9/4 * p

/-- The side length of the cubes. -/
def width (p t : ℝ) : ℕ := ⌈t ^ (-p)⌉₊

/-- The thickness of the removed collar. -/
def collar (p ε t : ℝ) : ℕ := ⌈(width p t : ℝ) * t ^ ε⌉₊

variable {p ε t : ℝ}

theorem rpow_le_rpow_of_le_one (h0 : 0 < t) (h1 : t ≤ 1) {a b : ℝ} (h : a ≤ b) : t ^ b ≤ t ^ a :=
  Real.rpow_le_rpow_of_exponent_ge h0 h1 h

theorem width_bounds (h0 : 0 < t) (h1 : t ≤ 1) (hp : 0 ≤ p) :
    t ^ (-p) ≤ width p t ∧ (width p t : ℝ) ≤ 2 * t ^ (-p) ∧ (1:ℝ) ≤ width p t := by
  have hx : 1 ≤ t ^ (-p) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos h0 h1 (by linarith)
  have hl := Nat.le_ceil (t ^ (-p))
  have hu := Nat.ceil_lt_add_one (zero_le_one.trans hx)
  exact ⟨hl, by unfold width; linarith, hx.trans hl⟩

/-- A positive power of a small number is eventually below a given bound. -/
theorem exists_small {e : ℝ} (he : 0 < e) {K : ℝ} (hK : 0 < K) :
    ∃ t₀, 0 < t₀ ∧ t₀ ≤ 1 ∧ ∀ t, 0 < t → t ≤ t₀ → K * t ^ e ≤ 1 := by
  refine ⟨min 1 ((1 / K) ^ (1 / e)), lt_min one_pos (by positivity), min_le_left _ _,
    fun t h0 ht => ?_⟩
  have h2 : t ^ e ≤ ((1 / K) ^ (1 / e)) ^ e :=
    Real.rpow_le_rpow h0.le (ht.trans (min_le_right _ _)) he.le
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel he.ne', Real.rpow_one] at h2
  calc K * t ^ e ≤ K * (1 / K) := mul_le_mul_of_nonneg_left h2 hK.le
    _ = 1 := mul_one_div_cancel hK.ne'

theorem Admissible.collar_bounds (A : Admissible p ε) (h0 : 0 < t) (h1 : t ≤ 1)
    (hs : 4 * t ^ ε ≤ 1) :
    4 ≤ collar p ε t ∧ collar p ε t ≤ width p t ∧
      (collar p ε t : ℝ) / width p t ≤ 2 * t ^ ε ∧
      (width p t : ℝ)^2 / collar p ε t ≤ width p t * t ^ (-ε) := by
  have hp : 0 ≤ p := by linarith [A.pos, A.side]
  obtain ⟨w1, w2, w3⟩ := width_bounds h0 h1 hp
  have hw : (0:ℝ) < width p t := by linarith
  have ht : 0 < t ^ ε := Real.rpow_pos_of_pos h0 _
  have hl := Nat.le_ceil ((width p t : ℝ) * t ^ ε)
  have hu := Nat.ceil_lt_add_one (mul_nonneg hw.le ht.le)
  change _ ≤ (collar p ε t : ℝ) at hl
  change (collar p ε t : ℝ) < _ at hu
  have hx : 1 ≤ t ^ ε * (width p t * t ^ ε) := by
    calc (1:ℝ) = t ^ ε * (t ^ (-(2*ε)) * t ^ ε) := by
          rw [← Real.rpow_add h0, ← Real.rpow_add h0,
            show ε + (-(2*ε) + ε) = 0 by ring, Real.rpow_zero]
      _ ≤ t ^ ε * (width p t * t ^ ε) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ ht.le) ht.le
          exact (rpow_le_rpow_of_le_one h0 h1 (by linarith [A.side])).trans w1
  have hy : 4 ≤ width p t * t ^ ε := by
    have hz : 0 ≤ width p t * t ^ ε := by positivity
    nlinarith
  refine ⟨by exact_mod_cast hy.trans hl, ?_, ?_, ?_⟩
  · refine Nat.ceil_le.mpr ?_
    exact mul_le_of_le_one_right hw.le (Real.rpow_le_one h0.le h1 A.pos.le)
  · rw [div_le_iff₀ hw]
    nlinarith
  · have hc : (0:ℝ) < collar p ε t := by linarith
    rw [div_le_iff₀ hc]
    calc (width p t : ℝ)^2 = width p t * t ^ (-ε) * (width p t * t ^ ε) := by
          have : t ^ (-ε) * t ^ ε = 1 := by rw [← Real.rpow_add h0]; norm_num
          linear_combination -(width p t : ℝ)^2 * this
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

/-- The noise used on the windows. -/
def noise (p ε t : ℝ) : ℝ := t ^ (3/4 * p + ε)

/-- The auxiliary field used on the windows. -/
def bias (ε t : ℝ) : ℝ := t ^ ((2 + 2 * ε) * (125/126))

/-- The bound of the truncated cube readings. -/
def height (b p ε t : ℝ) : ℝ := (3 * b + 1) * t ^ (-ε) * (width p t : ℝ)^3

theorem noise_sq (h0 : 0 < t) : noise p ε t ^ 2 = t ^ (3/2 * p + 2 * ε) := by
  rw [noise, sq, ← Real.rpow_add h0]
  congr 1
  ring

theorem width_cube_le (h0 : 0 < t) (h1 : t ≤ 1) (hp : 0 ≤ p) :
    (width p t : ℝ)^3 ≤ 8 * t ^ (-(3*p)) := by
  obtain ⟨_, w2, w3⟩ := width_bounds h0 h1 hp
  calc (width p t : ℝ)^3 ≤ (2 * t ^ (-p))^3 := pow_le_pow_left₀ (by linarith) w2 3
    _ = 8 * t ^ (-(3*p)) := by
      rw [mul_pow, ← Real.rpow_natCast (t ^ (-p)) 3, ← Real.rpow_mul h0.le]
      norm_num
      congr 1
      ring

theorem sqrt_width_le (h0 : 0 < t) (h1 : t ≤ 1) (hp : 0 ≤ p) :
    Real.sqrt ((width p t : ℝ)^3) ≤ 3 * t ^ (-(3/2*p)) := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, (width_cube_le h0 h1 hp).trans ?_⟩
  have he : (3 * t ^ (-(3/2*p)))^2 = 9 * t ^ (-(3*p)) := by
    rw [mul_pow, sq (t ^ _), ← Real.rpow_add h0]
    norm_num
    congr 1
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_pos_of_pos h0 _).le

/-- The five errors of the window estimate, each in units of `t^2`. -/
theorem Admissible.window_terms (A : Admissible p ε) {b : ℝ} (hb : 0 ≤ b) (h0 : 0 < t)
    (h1 : t ≤ 1) :
    let m := width p t
    let s := t^2 / 2
    s * height b p ε t * noise p ε t ^ 2 / Real.sqrt ((m:ℝ)^3) + s^2 * height b p ε t ^ 2 / (m:ℝ)^3 +
      bias ε t ^ (126/125 : ℝ) +
      s * height b p ε t * bias ε t ^ (1/250 : ℝ) / (noise p ε t * Real.sqrt ((m:ℝ)^3)) +
      s^2 * height b p ε t ^ 2 / ((m:ℝ)^3 * bias ε t * noise p ε t ^ 2) ≤
        t^2 / 2 * (16 * (3 * b + 1)^2 * t ^ ε) := by
  intro m s
  have hp : 0 ≤ p := by linarith [A.pos, A.side]
  have hε := A.pos
  have hg := A.gap
  obtain ⟨_, _, w3⟩ := width_bounds h0 h1 hp
  set a := 3 * b + 1 with ha
  have ha1 : 1 ≤ a := by linarith
  have ha2 : a ≤ a^2 := by nlinarith
  have hm : (0:ℝ) < (m:ℝ)^3 := by positivity
  set q := Real.sqrt ((m:ℝ)^3) with hq
  have hq0 : 0 < q := Real.sqrt_pos.mpr hm
  have hqq : q * q = (m:ℝ)^3 := Real.mul_self_sqrt hm.le
  have hqb : q ≤ 3 * t ^ (-(3/2*p)) := sqrt_width_le h0 h1 hp
  have hmb : (m:ℝ)^3 ≤ 8 * t ^ (-(3*p)) := width_cube_le h0 h1 hp
  have pp (x : ℝ) : 0 < t ^ x := Real.rpow_pos_of_pos h0 x
  have pm (x y : ℝ) : t ^ x * t ^ y = t ^ (x + y) := (Real.rpow_add h0 x y).symm
  have pi (x : ℝ) : (t ^ x)⁻¹ = t ^ (-x) := (Real.rpow_neg h0.le x).symm
  have p2 : t^2 = t ^ (2:ℝ) := (Real.rpow_two t).symm
  have ple {x : ℝ} (hx : ε ≤ x) : t ^ x ≤ t ^ ε := rpow_le_rpow_of_le_one h0 h1 hx
  have hH : height b p ε t = a * t ^ (-ε) * (q * q) := by rw [hqq]; rfl
  have hn : 0 < noise p ε t := pp _
  have hs0 : 0 ≤ s := by positivity
  have t1 : s * height b p ε t * noise p ε t ^ 2 / q ≤ s * (3 * a * t ^ ε) := by
    have he : s * height b p ε t * noise p ε t ^ 2 / q =
        s * (a * (t ^ (-ε) * noise p ε t ^ 2) * q) := by
      rw [hH]
      field_simp
    rw [he]
    refine mul_le_mul_of_nonneg_left ?_ hs0
    calc a * (t ^ (-ε) * noise p ε t ^ 2) * q ≤
          a * (t ^ (-ε) * noise p ε t ^ 2) * (3 * t ^ (-(3/2*p))) :=
            mul_le_mul_of_nonneg_left hqb (by positivity)
      _ = 3 * a * (t ^ (-ε) * t ^ (3/2*p + 2*ε) * t ^ (-(3/2*p))) := by rw [noise_sq h0]; ring
      _ = 3 * a * t ^ ε := by
          rw [pm, pm]
          congr 2
          ring
  have t2 : s^2 * height b p ε t ^ 2 / (m:ℝ)^3 ≤ s * (4 * a^2 * t ^ ε) := by
    have he : s^2 * height b p ε t ^ 2 / (m:ℝ)^3 =
        s * (a^2 * (t^2 * (t ^ (-ε) * t ^ (-ε))) / 2 * (m:ℝ)^3) := by
      rw [hH, hqq]
      simp only [s]
      field_simp
    rw [he]
    refine mul_le_mul_of_nonneg_left ?_ hs0
    calc a^2 * (t^2 * (t ^ (-ε) * t ^ (-ε))) / 2 * (m:ℝ)^3 ≤
          a^2 * (t^2 * (t ^ (-ε) * t ^ (-ε))) / 2 * (8 * t ^ (-(3*p))) :=
            mul_le_mul_of_nonneg_left hmb (by positivity)
      _ = 4 * a^2 * (t ^ (2:ℝ) * (t ^ (-ε) * t ^ (-ε)) * t ^ (-(3*p))) := by rw [p2]; ring
      _ ≤ 4 * a^2 * t ^ ε := by
          rw [pm, pm, pm]
          exact mul_le_mul_of_nonneg_left (ple (by linarith)) (by positivity)
  have t3 : bias ε t ^ (126/125 : ℝ) ≤ s * (2 * t ^ ε) := by
    have he : bias ε t ^ (126/125 : ℝ) = t^2 * t ^ (2*ε) := by
      rw [bias, ← Real.rpow_mul h0.le, p2, pm]
      congr 1
      ring
    rw [he]
    have h3 := mul_le_mul_of_nonneg_left (ple (by linarith : ε ≤ 2*ε)) (sq_nonneg t)
    simp only [s]
    linarith
  have t4 : s * height b p ε t * bias ε t ^ (1/250 : ℝ) / (noise p ε t * q) ≤
      s * (3 * a * t ^ ε) := by
    have hk : bias ε t ^ (1/250 : ℝ) = t ^ ((1 + ε) / 126) := by
      rw [bias, ← Real.rpow_mul h0.le]
      congr 1
      ring
    have he : s * height b p ε t * bias ε t ^ (1/250 : ℝ) / (noise p ε t * q) =
        s * (a * (t ^ (-ε) * t ^ ((1 + ε) / 126) * (noise p ε t)⁻¹) * q) := by
      rw [hH, hk]
      field_simp
    rw [he, noise, pi]
    refine mul_le_mul_of_nonneg_left ?_ hs0
    calc a * (t ^ (-ε) * t ^ ((1 + ε) / 126) * t ^ (-(3/4*p + ε))) * q ≤
          a * (t ^ (-ε) * t ^ ((1 + ε) / 126) * t ^ (-(3/4*p + ε))) * (3 * t ^ (-(3/2*p))) :=
            mul_le_mul_of_nonneg_left hqb (by have := pp; positivity)
      _ = 3 * a * (t ^ (-ε) * t ^ ((1 + ε) / 126) * t ^ (-(3/4*p + ε)) * t ^ (-(3/2*p))) := by ring
      _ ≤ 3 * a * t ^ ε := by
          rw [pm, pm, pm]
          exact mul_le_mul_of_nonneg_left (ple (by linarith)) (by positivity)
  have t5 : s^2 * height b p ε t ^ 2 / ((m:ℝ)^3 * bias ε t * noise p ε t ^ 2) ≤
      s * (4 * a^2 * t ^ ε) := by
    have hk : 0 < bias ε t := pp _
    have he : s^2 * height b p ε t ^ 2 / ((m:ℝ)^3 * bias ε t * noise p ε t ^ 2) =
        s * (a^2 * (t^2 * (t ^ (-ε) * t ^ (-ε)) * (bias ε t)⁻¹ * (noise p ε t ^ 2)⁻¹) / 2 *
          (m:ℝ)^3) := by
      rw [hH, hqq]
      simp only [s]
      field_simp
    rw [he, noise_sq h0, bias, pi, pi]
    refine mul_le_mul_of_nonneg_left ?_ hs0
    have hpos : 0 ≤ a^2 * (t^2 * (t ^ (-ε) * t ^ (-ε)) * t ^ (-((2 + 2*ε) * (125/126))) *
        t ^ (-(3/2*p + 2*ε))) / 2 := by
      have := pp (-ε)
      have := pp (-((2 + 2*ε) * (125/126)))
      have := pp (-(3/2*p + 2*ε))
      positivity
    refine (mul_le_mul_of_nonneg_left hmb hpos).trans ?_
    calc _ = 4 * a^2 * (t ^ (2:ℝ) * (t ^ (-ε) * t ^ (-ε)) * t ^ (-((2 + 2*ε) * (125/126))) *
          t ^ (-(3/2*p + 2*ε)) * t ^ (-(3*p))) := by rw [p2]; ring
      _ ≤ 4 * a^2 * t ^ ε := by
          rw [pm, pm, pm, pm, pm]
          exact mul_le_mul_of_nonneg_left (ple (by linarith)) (by positivity)
  have hf : s * (3 * a * t ^ ε) + s * (4 * a^2 * t ^ ε) + s * (2 * t ^ ε) + s * (3 * a * t ^ ε) +
      s * (4 * a^2 * t ^ ε) ≤ s * (16 * a^2 * t ^ ε) := by
    have hx : 0 ≤ s * t ^ ε := mul_nonneg hs0 (pp ε).le
    nlinarith
  exact (add_le_add (add_le_add (add_le_add (add_le_add t1 t2) t3) t4) t5).trans hf

/-- The scales meet the constraints of the window estimate for small angles. -/
theorem Admissible.exists_scale (A : Admissible p ε) {b C : ℝ} (hb : 0 ≤ b) (hC : 0 < C) :
    ∃ t₀, 0 < t₀ ∧ t₀ ≤ 1 ∧ ∀ t, 0 < t → t ≤ t₀ → 4 * t ^ ε ≤ 1 ∧
      36 * (t * ((b + 1) * (width p t : ℝ)^3)) ≤ 1 ∧
      C * (t^2 / 2) * height b p ε t ≤ noise p ε t ^ 2 * bias ε t := by
  have hp : 0 ≤ p := by linarith [A.pos, A.side]
  have hε := A.pos
  have hg := A.gap
  obtain ⟨r₁, r1, r1', k1⟩ := exists_small hε (by norm_num : (0:ℝ) < 4)
  obtain ⟨r₂, r2, r2', k2⟩ := exists_small hε (by positivity : 0 < 288 * (b + 1))
  obtain ⟨r₃, r3, r3', k3⟩ := exists_small hε (by positivity : 0 < 4 * C * (3 * b + 1))
  refine ⟨min r₁ (min r₂ r₃), lt_min r1 (lt_min r2 r3), (min_le_left _ _).trans r1', fun t h0 ht => ?_⟩
  have h1 : t ≤ 1 := ht.trans ((min_le_left _ _).trans r1')
  have m1 := k1 t h0 (ht.trans (min_le_left _ _))
  have m2 := k2 t h0 (ht.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have m3 := k3 t h0 (ht.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hmb := width_cube_le (p := p) h0 h1 hp
  have pp (x : ℝ) : 0 < t ^ x := Real.rpow_pos_of_pos h0 x
  have pm (x y : ℝ) : t ^ x * t ^ y = t ^ (x + y) := (Real.rpow_add h0 x y).symm
  have ple {x : ℝ} (hx : ε ≤ x) : t ^ x ≤ t ^ ε := rpow_le_rpow_of_le_one h0 h1 hx
  refine ⟨m1, ?_, ?_⟩
  · calc 36 * (t * ((b + 1) * (width p t : ℝ)^3)) ≤
          36 * (t * ((b + 1) * (8 * t ^ (-(3*p))))) := by gcongr
      _ = 288 * (b + 1) * (t ^ (1:ℝ) * t ^ (-(3*p))) := by rw [Real.rpow_one]; ring
      _ ≤ 288 * (b + 1) * t ^ ε := by
          rw [pm]
          exact mul_le_mul_of_nonneg_left (ple (by linarith)) (by positivity)
      _ ≤ 1 := m2
  · have hd : 0 < noise p ε t ^ 2 * bias ε t := by
      rw [noise_sq h0]
      exact mul_pos (pp _) (pp _)
    have he : noise p ε t ^ 2 * bias ε t = t ^ (3/2*p + 2*ε + (2 + 2*ε) * (125/126)) := by
      rw [noise_sq h0, bias, pm]
    calc C * (t^2 / 2) * height b p ε t ≤
          C * (t^2 / 2) * ((3*b+1) * t ^ (-ε) * (8 * t ^ (-(3*p)))) := by
            unfold height
            have := pp (-ε)
            gcongr
      _ = 4 * C * (3*b+1) * (t ^ (2:ℝ) * t ^ (-ε) * t ^ (-(3*p))) := by rw [Real.rpow_two]; ring
      _ ≤ 4 * C * (3*b+1) * (t ^ ε * (noise p ε t ^ 2 * bias ε t)) := by
          rw [he, pm, pm, pm]
          exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_le_one h0 h1 (by linarith))
            (by positivity)
      _ = 4 * C * (3*b+1) * t ^ ε * (noise p ε t ^ 2 * bias ε t) := by ring
      _ ≤ 1 * (noise p ε t ^ 2 * bias ε t) := mul_le_mul_of_nonneg_right m3 hd.le
      _ = _ := one_mul _

/-- The errors of the angle integration in units of `t^2`. -/
theorem Admissible.angle_terms (A : Admissible p ε) {b : ℝ} (hb : 0 ≤ b) (h0 : 0 < t)
    (h1 : t ≤ 1) :
    36 * b * t^2 / width p t + 29700 * (b + 1)^3 * t^3 * (width p t : ℝ)^6 ≤
      t^2 / 2 * (4000000 * (b + 1)^3 * t ^ ε) := by
  have hp : 0 ≤ p := by linarith [A.pos, A.side]
  have hε := A.pos
  have hg := A.gap
  obtain ⟨w1, _, w3⟩ := width_bounds h0 h1 hp
  have hmb := width_cube_le (p := p) h0 h1 hp
  have pp (x : ℝ) : 0 < t ^ x := Real.rpow_pos_of_pos h0 x
  have pm (x y : ℝ) : t ^ x * t ^ y = t ^ (x + y) := (Real.rpow_add h0 x y).symm
  have ple {x : ℝ} (hx : ε ≤ x) : t ^ x ≤ t ^ ε := rpow_le_rpow_of_le_one h0 h1 hx
  have hw : (0:ℝ) < width p t := by linarith
  have e1 : 36 * b * t^2 / width p t ≤ 36 * b * t^2 * t ^ ε := by
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc (width p t : ℝ)⁻¹ ≤ (t ^ (-p))⁻¹ := inv_anti₀ (pp _) w1
      _ = t ^ p := by rw [Real.rpow_neg h0.le, inv_inv]
      _ ≤ t ^ ε := ple (by linarith [A.side])
  have e2 : 29700 * (b + 1)^3 * t^3 * (width p t : ℝ)^6 ≤ 1900800 * (b+1)^3 * t^2 * t ^ ε := by
    have hs : (width p t : ℝ)^6 ≤ 64 * t ^ (-(6*p)) := by
      calc (width p t : ℝ)^6 = ((width p t : ℝ)^3)^2 := by ring
        _ ≤ (8 * t ^ (-(3*p)))^2 := pow_le_pow_left₀ (by positivity) hmb 2
        _ = 64 * t ^ (-(6*p)) := by
          rw [mul_pow, sq (t ^ _), pm]
          norm_num
          congr 1
          ring
    calc 29700 * (b + 1)^3 * t^3 * (width p t : ℝ)^6 ≤
          29700 * (b + 1)^3 * t^3 * (64 * t ^ (-(6*p))) :=
            mul_le_mul_of_nonneg_left hs (by positivity)
      _ = 1900800 * (b + 1)^3 * t^2 * (t ^ (1:ℝ) * t ^ (-(6*p))) := by rw [Real.rpow_one]; ring
      _ ≤ _ := by
          rw [pm]
          exact mul_le_mul_of_nonneg_left (ple (by linarith)) (by positivity)
  have h3 : b ≤ (b+1)^3 := by nlinarith [sq_nonneg b, mul_nonneg hb (sq_nonneg b)]
  have hx : 0 ≤ t^2 * t ^ ε := mul_nonneg (sq_nonneg t) (pp ε).le
  have h4 := mul_le_mul_of_nonneg_right h3 hx
  have h5 : 0 ≤ (b+1)^3 * (t^2 * t ^ ε) := by positivity
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle
end
