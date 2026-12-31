module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Connected
public import ONModel3D.StatisticalMechanics.Cylinder.Infrared.Origin
public import ONModel3D.StatisticalMechanics.Cylinder.Infrared.Definition
import ONModel3D.StatisticalMechanics.Cylinder.Connected.Pair
import Mathlib.Tactic

/-! The longitudinal zero frequency is a rescaled pressure curvature.
Once the magnetization is separated from zero, the connected estimate
and the coarse pairing bound control it throughout the field window. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Longitudinal

open Filter Shape
open Excess (lower upper)

variable {N L : ℕ+} {β ρ m δ t : ℝ} {r : ℕ} [NeZero r]

theorem origin (N L : ℕ+) (β ρ m : ℝ) (r : ℕ) [NeZero r] (t : ℝ) :
    scaledSpectrum N L β ρ m r t 0 0 =
      longitudinal N L β ρ m r t / (ρ * r * L.val) := by
  rw [scaledSpectrum, spectrum_origin, longitudinal, scaleField, volume]
  by_cases hρ : ρ = 0
  · simp [hρ]
  by_cases hm : m = 0
  · simp [hm]
  have hr := NeZero.pos r
  have hL := width_pos L
  field_simp

private theorem response {a b y z K : ℝ} (hm : 0 < m) (ha : m/2 ≤ a)
    (hb : 1 ≤ b) (hy : 0 ≤ y) (hz : z ≤ K * b^2)
    (hc : b^2 * |a^2 * y - m^2 * z| ≤ 1) :
    y ≤ (1 + m^2 * K) / (m/2)^2 * b^2 := by
  have hb' : 1 ≤ b^2 := one_le_pow₀ hb
  have he := (le_abs_self _).trans ((le_mul_of_one_le_left (abs_nonneg _) hb').trans hc)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < (m/2)^2), mul_comm y]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ha 2) hy).trans ?_
  linarith only [he, hb', mul_le_mul_of_nonneg_left hz (sq_nonneg m)]

theorem susceptibility (hm : 0 < m) (hδ : 0 < δ) (hi : Rough N β ρ m r δ)
    (hc : Shape.Connected N β ρ m r δ)
    (ha : ∀ᶠ L in widths, ∀ t ∈ Set.Icc (lower δ L) (2 * upper δ L),
      m / 2 ≤ magnetic N L β ρ m r t) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L in widths, ∀ t ∈ Set.Icc (lower δ L) (2 * upper δ L),
      longitudinal N L β ρ m r t ≤ C * upper δ L ^ 2 := by
  obtain ⟨K,hK,hpair⟩ := Connected.pairing_bound hi
  refine ⟨(1 + m^2 * K) / (m/2)^2, by positivity, ?_⟩
  filter_upwards [hpair,hc 1 zero_lt_one,ha] with L hp he hu t ht
  have hb : 1 ≤ upper δ L := Real.one_le_rpow (by exact_mod_cast L.pos) hδ.le
  exact response hm (hu t ht) hb (mul_nonneg (sq_nonneg _)
    (ProbabilityTheory.variance_nonneg ..)) (hp t ht) (he t ht)

theorem spectrum_le {K : ℝ} {k : Frequency} (hρ : 0 < ρ) (hd : δ ≤ 1/4)
    (hK : 0 ≤ K) (hk : spectrum N L β ρ m r t 0 k ≤ spectrum N L β ρ m r t 0 0)
    (h : longitudinal N L β ρ m r t ≤ K * upper δ L ^ 2) :
    |scaledSpectrum N L β ρ m r t 0 k| ≤ (K / (ρ * r)) / Real.sqrt L.val := by
  have hL := width_pos L
  have hr := NeZero.pos r
  have hu : upper δ L ^ 2 ≤ Real.sqrt L.val := by
    rw [upper, ← Real.rpow_mul_natCast hL.le, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast L.pos) (by norm_num; linarith)
  have h₀ : 0 ≤ scaledSpectrum N L β ρ m r t 0 k :=
    mul_nonneg (by positivity) (div_nonneg (spectrum_nonneg ..) (sq_nonneg _))
  rw [abs_of_nonneg h₀]
  calc
    _ ≤ scaledSpectrum N L β ρ m r t 0 0 :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hk (sq_nonneg _))
        (by positivity : 0 ≤ ρ / m^2)
    _ ≤ K * Real.sqrt L.val / (ρ * r * L.val) := by
      rw [origin]
      exact div_le_div_of_nonneg_right (h.trans
        (mul_le_mul_of_nonneg_left hu hK)) (by positivity)
    _ = _ := by
      have hs := Real.sqrt_pos.mpr hL
      field_simp
      rw [Real.sq_sqrt hL.le]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Longitudinal
