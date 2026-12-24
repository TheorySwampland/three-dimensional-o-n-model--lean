module

public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Recover
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The powers of the expected loss in a finite set along one stay. The squares of the
differences of the root of the power at the jumps are paid by the source,
continuity/scalar-variance/potential.md (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open MeasureTheory Function Set Filter ProbabilityTheory
open Color hiding climb rise excess
open Mark (Axes)
open Directional (adjacent)
open scoped Classical Topology ENNReal

variable {N : ℕ+} {β K p θ : ℝ} {E : Axes N} {x y : Site} {η : SpinConfiguration N}
  {Λ : Finset Site} {W r : Site → SpinConfiguration N → ℝ}

theorem rest_during (h : η ∈ inner β E) (hθ : θ ∈ Ico 0 (rest E x η)) :
    rest E x (swirlAt E x θ η) = rest E x η - θ := by
  rcases hθ.1.eq_or_lt with h0 | h0
  · rw [← h0, swirlAt_zero, sub_zero]
  · have hq : θ ∈ Ioo 0 (Real.pi / 2) := ⟨h0, hθ.2.trans (rest_lt E x η)⟩
    exact rest_forward (covered_of_inner h) hq ((ahead_iff h hq).mpr hθ.2)

/-- The weights of two consecutive parts of a stay multiply. -/
theorem fade_mul_gain (hβ : 0 < β) (h : η ∈ inner β E) (hθ : θ ∈ Ico 0 (rest E x η)) (t : ℝ) :
    fade β E x η θ * gain β E x (swirlAt E x θ η) t = gain β E x η (t + θ) := by
  obtain ⟨hi, hp, hl, hq⟩ := during hβ h hθ
  have hm := (hi x).2.2.1.ne'
  have h1 : level E x (swirlAt E x θ η) t = level E x η (t + θ) := by
    rw [level, hq, congrFun hp x, update_self, level, level, Real.cos_add, Real.sin_add]
    ring
  have h2 := tilt_update hβ.le (amplitude_nonneg' E.p η) x hl.le (level E x η (t + θ))
  rw [fade_eq hβ h hθ, gain, gain, gain, h1, hp, ← h2]
  rw [hp] at hm
  field_simp

/-- The jumps out of x to values of a function, as a rate. -/
def leap (β : ℝ) (E : Axes N) (x y : Site) (η : SpinConfiguration N) : ℝ :=
  β * (amplitude E.q η x * height β 0 (amplitude E.p η) y)

theorem leap_nonneg (hβ : 0 ≤ β) (E : Axes N) (x y : Site) (η : SpinConfiguration N) :
    0 ≤ leap β E x y η := mul_nonneg hβ (mul_nonneg (amplitude_nonneg' _ _ _)
  (height_nonneg hβ le_rfl (amplitude_nonneg' _ _) y))

theorem measurable_leap (hβ : 0 ≤ β) (E : Axes N) (x y : Site) : Measurable (leap β E x y) :=
  ((measurable_height_abs E.q x).mul (measurable_height hβ 0 (Local.axisP E) y)).const_mul β

/-- The squares of the differences at the jumps. -/
def rough (β : ℝ) (E : Axes N) (p : ℝ) (W : Site → SpinConfiguration N → ℝ) (x : Site)
    (η : SpinConfiguration N) : ℝ :=
  ∑ y ∈ adjacent x, leap β E x y η * (W x η ^ (p / 2) - W y η ^ (p / 2)) ^ 2

/-- The powers after the jumps and the source. -/
def gained (β : ℝ) (E : Axes N) (p : ℝ) (W r : Site → SpinConfiguration N → ℝ) (x : Site)
    (η : SpinConfiguration N) : ℝ :=
  ∑ y ∈ adjacent x, leap β E x y η * W y η ^ p +
    p * (magnet β 0 (amplitude E.p η) x * r x η * W x η ^ (p - 1))

/-- The powers along one stay. The function W solves the equation of the paths in
the integrated form. -/
theorem power_stay (hβ : 0 < β) (hp : 2 ≤ p) (hη : η ∈ inner β E) (hW : ∀ y, Measurable (W y))
    (hr : ∀ y, Measurable (r y)) (hW0 : ∀ y η, 0 ≤ W y η) (hr0 : ∀ y η, 0 ≤ r y η)
    (hK : ∀ η ∈ inner β E, W x η ≤ K) (heq : ∀ η ∈ inner β E, ENNReal.ofReal (W x η) =
      act (hold β E) (fun w => ENNReal.ofReal (flow β E W r w.1 w.2)) (x, η)) :
    ENNReal.ofReal (W x η ^ p) +
        act (hold β E) (fun w => ENNReal.ofReal (rough β E p W w.1 w.2)) (x, η) ≤
      act (hold β E) (fun w => ENNReal.ofReal (gained β E p W r w.1 w.2)) (x, η) := by
  have hroughm (x : Site) : Measurable (rough β E p W x) :=
    Finset.measurable_fun_sum _ fun y _ => (measurable_leap hβ.le E x y).mul
      ((((hW x).pow_const _).sub ((hW y).pow_const _)).pow_const 2)
  have hgainedm (x : Site) : Measurable (gained β E p W r x) :=
    (Finset.measurable_fun_sum _ fun y _ => (measurable_leap hβ.le E x y).mul
      ((hW y).pow_const _)).add ((((measurable_magnet' hβ.le (Local.axisP E) x).mul (hr x)).mul
        ((hW x).pow_const _)).const_mul p)
  have hrough0 (x : Site) (η : SpinConfiguration N) : 0 ≤ rough β E p W x η :=
    Finset.sum_nonneg fun y _ => mul_nonneg (leap_nonneg hβ.le E x y η) (sq_nonneg _)
  have hgained0 (x : Site) (η : SpinConfiguration N) : 0 ≤ gained β E p W r x η :=
    add_nonneg (Finset.sum_nonneg fun y _ => mul_nonneg (leap_nonneg hβ.le E x y η)
      (Real.rpow_nonneg (hW0 y η) p)) (mul_nonneg (by linarith) (mul_nonneg (mul_nonneg
        (magnet_nonneg hβ.le le_rfl (amplitude_nonneg' _ _) x) (hr0 x η))
          (Real.rpow_nonneg (hW0 x η) _)))
  have hT := rest_pos hη x
  let T := rest E x η
  let φ (θ : ℝ) := gain β E x η θ * flow β E W r x (swirlAt E x θ η)
  let σ (θ : ℝ) := amplitude E.q (swirlAt E x θ η) x * gain β E x η θ *
    pressure β (amplitude E.p (swirlAt E x θ η)) x
  let f (θ : ℝ) := W x (swirlAt E x θ η)
  have hg0 (θ : ℝ) : 0 ≤ gain β E x η θ := (gain_pos hη).le
  have hφ0 (θ : ℝ) : 0 ≤ φ θ := mul_nonneg (hg0 θ) (flow_nonneg hβ.le hW0 hr0 _ _)
  have hφm : Measurable φ := (measurable_gain hβ.le E x η).mul
    ((measurable_flow hβ.le E hW hr x).comp (measurable_along E x η))
  have hflow := measurable_flow_state hβ.le E hW hr
  have hstart : ENNReal.ofReal (W x η) = ∫⁻ θ in Ioo 0 T, ENNReal.ofReal (φ θ) :=
    (heq η hη).trans (act_hold_flow hβ.le hη hW hr)
  have hφi : IntegrableOn φ (Ioo 0 T) := by
    refine ⟨hφm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall hφ0), ← hstart]
    exact ENNReal.ofReal_lt_top
  have hlater (θ : ℝ) (hθ : θ ∈ Ico 0 T) : fade β E x η θ * f θ = ∫ t in θ..T, φ t := by
    have hi := (during hβ hη hθ).1
    have hfade : 0 ≤ fade β E x η θ := by
      rw [fade_eq hβ hη hθ]
      exact mul_nonneg (hg0 θ) (hi x).2.2.1.le
    have h1 : ENNReal.ofReal (fade β E x η θ * f θ) = ∫⁻ t in Ioo θ T, ENNReal.ofReal (φ t) := by
      rw [ENNReal.ofReal_mul hfade, heq _ hi, act_hold_flow hβ.le hi hW hr,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, rest_during hη hθ,
        ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
        ← lintegral_add_right_eq_self (fun t => (Ioo θ T).indicator
          (fun t => ENNReal.ofReal (φ t)) t) θ]
      refine lintegral_congr fun t => ?_
      by_cases ht : t ∈ Ioo 0 (rest E x η - θ)
      · have ht' : t + θ ∈ Ioo θ T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [indicator_of_mem ht, indicator_of_mem ht', ← ENNReal.ofReal_mul hfade, ← mul_assoc,
          fade_mul_gain hβ hη hθ, swirlAt_add]
      · have ht' : t + θ ∉ Ioo θ T := fun h2 => ht ⟨by linarith [h2.1], by
          have h3 : t + θ < rest E x η := h2.2
          linarith⟩
        rw [indicator_of_notMem ht, indicator_of_notMem ht']
    have hsub : Ioo θ T ⊆ Ioo 0 T := Ioo_subset_Ioo_left hθ.1
    rw [← ofReal_integral_eq_lintegral_ofReal (hφi.mono_set hsub) (.of_forall hφ0)] at h1
    rw [intervalIntegral.integral_of_le hθ.2.le, integral_Ioc_eq_integral_Ioo]
    exact (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg hfade (hW0 _ _))
      (setIntegral_nonneg measurableSet_Ioo fun t _ => hφ0 t)).mp h1
  have hmain := power_descent (T := T) (B := K) (p := p) (S := fade β E x η) (σ := σ) (φ := φ)
    (f := f) (D := fun θ => gain β E x η θ * rough β E p W x (swirlAt E x θ η))
    (G := fun θ => gain β E x η θ * gained β E p W r x (swirlAt E x θ η)) hT (by linarith)
    (fun θ hθ => hasDerivAt_fade hβ hη hθ)
    (fun θ _ => mul_nonneg (mul_nonneg (amplitude_nonneg' _ _ _) (hg0 θ))
      (pressure_nonneg hβ.le (amplitude_nonneg' _ _) x))
    (fun θ hθ => by
      rw [fade_eq hβ hη hθ]
      exact mul_pos (gain_pos hη) ((during hβ hη hθ).1 x).2.2.1) (fade_zero hη x)
    (tendsto_fade hβ.le hη x) hφi hlater
    (fun θ hθ => ⟨hW0 _ _, hK _ (during hβ hη hθ).1⟩)
    ((measurable_gain hβ.le E x η).mul ((hroughm x).comp (measurable_along E x η)))
    ((measurable_gain hβ.le E x η).mul ((hgainedm x).comp (measurable_along E x η)))
    (fun θ _ => mul_nonneg (hg0 θ) (hrough0 _ _)) (fun θ _ => mul_nonneg (hg0 θ) (hgained0 _ _))
    (fun θ _ => by
      let ζ := swirlAt E x θ η
      have h1 (y : Site) (_ : y ∈ adjacent x) := mul_le_mul_of_nonneg_left
        (sq_root_le hp (hW0 x ζ) (hW0 y ζ)) (leap_nonneg hβ.le E x y ζ)
      have h2 := Finset.sum_le_sum h1
      have h3 : ∑ y ∈ adjacent x, leap β E x y ζ * ((W x ζ ^ (p / 2) - W y ζ ^ (p / 2)) ^ 2 +
          p * W x ζ ^ (p - 1) * W y ζ - (p - 1) * W x ζ ^ p) = rough β E p W x ζ +
            p * W x ζ ^ (p - 1) * ∑ y ∈ adjacent x, leap β E x y ζ * W y ζ -
              (p - 1) * W x ζ ^ p * (amplitude E.q ζ x * pressure β (amplitude E.p ζ) x) := by
        rw [rough, pressure, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [leap]
        ring
      rw [h3] at h2
      have h4 := mul_le_mul_of_nonneg_left h2 (hg0 θ)
      have h5 : flow β E W r x ζ = ∑ y ∈ adjacent x, leap β E x y ζ * W y ζ +
        magnet β 0 (amplitude E.p ζ) x * r x ζ := rfl
      have h6 : gained β E p W r x ζ = ∑ y ∈ adjacent x, leap β E x y ζ * W y ζ ^ p +
        p * (magnet β 0 (amplitude E.p ζ) x * r x ζ * W x ζ ^ (p - 1)) := rfl
      change gain β E x η θ * rough β E p W x ζ + (p * W x ζ ^ (p - 1) *
        (gain β E x η θ * flow β E W r x ζ) - (p - 1) * (amplitude E.q ζ x * gain β E x η θ *
          pressure β (amplitude E.p ζ) x) * W x ζ ^ p) ≤ gain β E x η θ * gained β E p W r x ζ
      rw [h5, h6]
      linarith)
  have hR : Measurable fun w : State N => ENNReal.ofReal (rough β E p W w.1 w.2) :=
    measurable_state fun x => (hroughm x).ennreal_ofReal
  have hG : Measurable fun w : State N => ENNReal.ofReal (gained β E p W r w.1 w.2) :=
    measurable_state fun x => (hgainedm x).ennreal_ofReal
  rw [act_hold_eq hβ.le hη hR, act_hold_eq hβ.le hη hG]
  simp only [f, swirlAt_zero, ENNReal.ofReal_mul (hg0 _)] at hmain
  exact hmain

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
