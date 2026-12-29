module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Rapidity.Patch
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exponentially small chart error and a small inner disk give nearly
the same exponential rate on any prescribed smaller disk. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Sharp.Rapidity

open Metric

private theorem choose_radius {c A ε : ℝ} (hc : 0 < c) (hcA : c < A) (he : 0 < ε) :
    ∃ L : ℝ, A < L ∧ (1 - ε) * Real.log (L / c) ≤ Real.log (L / A) := by
  have hA := hc.trans hcA
  let s := Real.log (A / c)
  have hs : 0 < s := Real.log_pos ((one_lt_div hc).mpr hcA)
  let L := A * Real.exp (s / ε)
  have hL : A < L := by
    simpa only [L, mul_one] using
      mul_lt_mul_of_pos_left (Real.one_lt_exp_iff.mpr (div_pos hs he)) hA
  have hLA : L / A = Real.exp (s / ε) := by
    dsimp only [L]
    rw [mul_comm A, mul_div_cancel_right₀ _ hA.ne']
  have hLc : L / c = (A / c) * Real.exp (s / ε) := by dsimp only [L]; ring
  refine ⟨L, hL, ?_⟩
  rw [hLA, hLc, Real.log_mul (div_pos hA hc).ne' (Real.exp_pos _).ne', Real.log_exp]
  change (1 - ε) * (s + s / ε) ≤ s / ε
  have hs' : (s / ε) * ε = s := div_mul_cancel₀ _ he.ne'
  nlinarith only [hs', mul_nonneg he.le hs.le]

private theorem degree_bounds {c A L ε E : ℝ} (hc : 0 < c) (hcA : c < A) (hAL : A < L)
    (hE : 0 ≤ E) (hchoose : (1 - ε) * Real.log (L / c) ≤ Real.log (L / A)) :
    let m := ⌊E / Real.log (L / c)⌋₊
    Real.exp (-E) * (L / c) ^ m ≤ 1 ∧
      (A / L) ^ m ≤ (L / A) * Real.exp (-((1 - ε) * E)) := by
  have hA := hc.trans hcA
  have hL := hA.trans hAL
  let p := Real.log (L / c)
  let q := Real.log (L / A)
  let m := ⌊E / p⌋₊
  have hp : 0 < p := Real.log_pos ((one_lt_div hc).mpr (hcA.trans hAL))
  have hq : 0 < q := Real.log_pos ((one_lt_div hA).mpr hAL)
  have hm₁ : (m : ℝ) * p ≤ E := (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg hE hp.le))
  have hm₂ : (E / p) * q ≤ ((m : ℝ) + 1) * q :=
    mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (E / p)).le hq.le
  constructor
  · have h := Real.exp_le_exp.mpr (show -E + (m : ℝ) * p ≤ 0 by linarith only [hm₁])
    simpa only [Real.exp_add, Real.exp_natCast_mul, show Real.exp p = L / c from
      Real.exp_log (div_pos hL hc), Real.exp_zero] using h
  · have hratio : 1 - ε ≤ q / p := (le_div_iff₀ hp).mpr hchoose
    have hrate : (1 - ε) * E ≤ ((m : ℝ) + 1) * q := calc
      _ ≤ (q / p) * E := mul_le_mul_of_nonneg_right hratio hE
      _ = (E / p) * q := by ring
      _ ≤ _ := hm₂
    have hexp : Real.exp q = L / A := Real.exp_log (div_pos hL hA)
    have hneg : Real.exp (-q) = A / L := by rw [Real.exp_neg, hexp, inv_div]
    calc
      (A / L) ^ m = Real.exp ((m : ℝ) * (-q)) := by rw [Real.exp_natCast_mul, hneg]
      _ ≤ Real.exp (q + -((1 - ε) * E)) := Real.exp_le_exp.mpr (by nlinarith only [hrate])
      _ = _ := by rw [Real.exp_add, hexp]

theorem weighted {r A ε : ℝ} (hr : 0 < r) (hA : r < A) (he : 0 < ε) :
    ∃ L : ℝ, A < L ∧ ∀ {ρ b : ℝ}, 0 < ρ → ρ < r / 2 → 0 < b →
      ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (F : ℂ → ℂ),
        (∀ z : ℂ, ‖z‖ ≤ L + ρ → ‖F z‖ ≤ 1) →
        (∀ z : ℂ, ‖z‖ ≤ r → ‖F z‖ ≤ Real.exp (-(N : ℝ) * b)) →
        (∀ z : ℂ, r < ‖z‖ → ‖z‖ < L → ∃ f : ℂ → ℂ,
          DifferentiableOn ℂ f (ball z (2 * ρ)) ∧
          ∀ w ∈ closedBall z ρ, ‖F w - f w‖ ≤ Real.exp (-(N : ℝ) * b)) →
        ∀ z : ℂ, ‖z‖ ≤ A → ‖F z‖ ≤ C * Real.exp (-(N : ℝ) * ((1 - ε) * b)) := by
  let c := r / 2
  have hc : 0 < c := half_pos hr
  have hcr : c < r := half_lt_self hr
  have hcA := hcr.trans hA
  have hA₀ := hr.trans hA
  obtain ⟨L, hAL, hchoose⟩ := choose_radius hc hcA he
  have hL := hA₀.trans hAL
  refine ⟨L, hAL, ?_⟩
  intro ρ b hρ hρr hb
  let K := 2 * Real.exp ((L + ρ) ^ 2) / (1 - Real.exp (-(ρ ^ 2)))
  let C := max 1 (2 * K * (L / A))
  refine ⟨C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro N F hF hsmall hpatch
  let E := (N : ℝ) * b
  let m := ⌊E / Real.log (L / c)⌋₊
  let W (z : ℂ) := (((L : ℂ) / z) ^ m)
  let G (z : ℂ) := if ‖z‖ ≤ c then 0 else F z * W z
  have hE : 0 ≤ E := mul_nonneg (Nat.cast_nonneg _) hb.le
  have hEeq : -(N : ℝ) * b = -E := neg_mul _ _
  have hrate : -(N : ℝ) * ((1 - ε) * b) = -((1 - ε) * E) := by dsimp only [E]; ring
  obtain ⟨hbudget, hrecover⟩ := degree_bounds hc hcA hAL hE hchoose
  have hnorm (z : ℂ) : ‖W z‖ = (L / ‖z‖) ^ m := by
    dsimp only [W]
    rw [norm_pow, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
  have hW (z : ℂ) (hz : c < ‖z‖) : ‖W z‖ ≤ (L / c) ^ m := by
    rw [hnorm]
    exact pow_le_pow_left₀ (div_nonneg hL.le (norm_nonneg _))
      (div_le_div_of_nonneg_left hL.le hc hz.le) m
  have hGbounded : ∃ B : ℝ, ∀ z : ℂ, ‖z‖ ≤ L + ρ → ‖G z‖ ≤ B := by
    refine ⟨(L / c) ^ m, fun z hz => ?_⟩
    by_cases hzc : ‖z‖ ≤ c
    · simpa only [G, ite_eq_left hzc, norm_zero] using pow_nonneg (div_nonneg hL.le hc.le) m
    simp only [G, ite_eq_right hzc, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hF z hz)).trans (hW z (lt_of_not_ge hzc))
  have hGedge (z : ℂ) (hz : ‖z‖ ≤ L + ρ) (hout : ‖z‖ ≤ r ∨ L ≤ ‖z‖) :
      ‖G z‖ ≤ 1 := by
    by_cases hzc : ‖z‖ ≤ c
    · simp [G, hzc]
    have hzpos := hc.trans (lt_of_not_ge hzc)
    simp only [G, ite_eq_right hzc, norm_mul]
    rcases hout with hzr | hzL
    · have hs := hsmall z hzr
      rw [hEeq] at hs
      exact (mul_le_mul hs (hW z (lt_of_not_ge hzc))
        (norm_nonneg _) (Real.exp_pos _).le).trans hbudget
    · have hw : ‖W z‖ ≤ 1 := by
        rw [hnorm]
        exact pow_le_one₀ (div_nonneg hL.le hzpos.le) ((div_le_one hzpos).mpr hzL)
      exact (mul_le_of_le_one_left (norm_nonneg _) (hF z hz)).trans hw
  have hGpatch (z : ℂ) (hzr : r < ‖z‖) (hzL : ‖z‖ < L) : ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g (ball z (2 * ρ)) ∧ ∀ w ∈ closedBall z ρ, ‖G w - g w‖ ≤ 1 := by
    obtain ⟨f, hf, hloc⟩ := hpatch z hzr hzL
    have hnonzero (w : ℂ) (hw : w ∈ ball z (2 * ρ)) : w ≠ 0 := by
      rintro rfl
      have hd := mem_ball.mp hw
      rw [dist_zero_left] at hd
      linarith only [hd, hzr, hρr]
    have hd : DifferentiableOn ℂ (fun w : ℂ => (L : ℂ) / w) (ball z (2 * ρ)) :=
      (differentiable_const (L : ℂ)).differentiableOn.div differentiableOn_id hnonzero
    refine ⟨fun w => f w * W w, hf.mul (hd.pow m), fun w hw => ?_⟩
    have hd' := mem_closedBall.mp hw
    rw [dist_eq_norm] at hd'
    have hs := norm_add_le (z - w) w
    rw [sub_add_cancel, norm_sub_rev z w] at hs
    have hwc : c < ‖w‖ := by dsimp only [c]; linarith only [hs, hd', hzr, hρr]
    have hloc' := hloc w hw
    rw [hEeq] at hloc'
    simp only [G, ite_eq_right (not_le.mpr hwc), ← sub_mul, norm_mul]
    exact (mul_le_mul hloc' (hW w hwc) (norm_nonneg _) (Real.exp_pos _).le).trans hbudget
  have hpack := patch_bound hr (hA.trans hAL) hρ zero_le_one zero_le_one hGpatch hGedge hGbounded
  change 0 < K ∧ ∀ z : ℂ, ‖z‖ ≤ L → ‖G z‖ ≤ K * (1 + 1) at hpack
  obtain ⟨hK, hG⟩ := hpack
  intro z hz
  rw [hrate]
  by_cases hzc : ‖z‖ ≤ c
  · have hs := hsmall z (hzc.trans hcr.le)
    rw [hEeq] at hs
    calc
      _ ≤ Real.exp (-E) := hs
      _ ≤ Real.exp (-((1 - ε) * E)) :=
        Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg he.le hE])
      _ ≤ C * Real.exp (-((1 - ε) * E)) :=
        le_mul_of_one_le_left (Real.exp_pos _).le (le_max_left _ _)
  · have hzpos := hc.trans (lt_of_not_ge hzc)
    have hcancel : ‖W z‖ * (‖z‖ / L) ^ m = 1 := by
      rw [hnorm, ← mul_pow, div_mul_div_comm, mul_comm L,
        div_self (mul_ne_zero hzpos.ne' hL.ne'), one_pow]
    have hzG := hG z (hz.trans hAL.le)
    calc
      ‖F z‖ = ‖G z‖ * (‖z‖ / L) ^ m := by
        simp only [G, ite_eq_right hzc, norm_mul, mul_assoc, hcancel, mul_one]
      _ ≤ 2 * K * (A / L) ^ m := by
        have hg : ‖G z‖ ≤ 2 * K := hzG.trans_eq (by ring)
        have hp := pow_le_pow_left₀ (div_nonneg (norm_nonneg z) hL.le)
          (div_le_div_of_nonneg_right hz hL.le) m
        exact mul_le_mul hg hp (pow_nonneg (div_nonneg (norm_nonneg _) hL.le) _)
          (mul_nonneg zero_le_two hK.le)
      _ ≤ 2 * K * ((L / A) * Real.exp (-((1 - ε) * E))) :=
        mul_le_mul_of_nonneg_left hrecover (mul_nonneg zero_le_two hK.le)
      _ ≤ C * Real.exp (-((1 - ε) * E)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Sharp.Rapidity
end
