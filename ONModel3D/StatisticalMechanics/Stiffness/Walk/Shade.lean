module

public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Quadrant
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Measurable
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The change of variables of the environment under the rotation of one spin. The
signs are averaged at both ends of the rotation, which gives the density as a
product over the two colours, continuity/scalar-variance/field.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open MeasureTheory
open Color
open Mark (Axes)
open Directional (adjacent)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open scoped InnerProductSpace ENNReal

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)} {x : Site}
  {t : ℝ} {σ η : SpinConfiguration N} {b c : Bool} {H : SpinConfiguration N → ℝ≥0∞}

theorem measurable_coordinate (v : SpinSpace N) (x : Site) :
    Measurable fun σ : SpinConfiguration N => coordinate v σ x :=
  (continuous_coordinate_at v x).measurable

theorem measurable_height_abs (v : SpinSpace N) (x : Site) :
    Measurable fun σ : SpinConfiguration N => amplitude v σ x :=
  (measurable_coordinate v x).abs

theorem measurableSet_ahead (E : Axes N) (x : Site) (t : ℝ) : MeasurableSet (ahead E x t) := by
  have hp := measurable_height_abs E.p x
  have hq := measurable_height_abs E.q x
  exact (measurableSet_lt measurable_const hp).inter ((measurableSet_lt measurable_const hq).inter
    (measurableSet_lt measurable_const ((hp.mul_const _).sub (hq.mul_const _))))

theorem measurableSet_behind (E : Axes N) (x : Site) (t : ℝ) : MeasurableSet (behind E x t) := by
  have hp := measurable_height_abs E.p x
  have hq := measurable_height_abs E.q x
  exact (measurableSet_lt measurable_const hp).inter ((measurableSet_lt measurable_const hq).inter
    (measurableSet_lt measurable_const ((hq.mul_const _).sub (hp.mul_const _))))

theorem sum_sign {u v : ℝ} (P : ℝ → ℝ → Prop) (z : ℝ≥0∞) [∀ u v, Decidable (P u v)] :
    (∑ b, ∑ c, if 0 < sign b * u ∧ 0 < sign c * v ∧ P (sign b * u) (sign c * v) then z else 0) =
      if 0 < |u| ∧ 0 < |v| ∧ P |u| |v| then z else 0 := by
  have h1 (r : ℝ) (hr : 0 < r) : 0 < sign true * r ∧ ¬ 0 < sign false * r := by
    simp [sign, hr, hr.le]
  have h2 (r : ℝ) (hr : r < 0) : ¬ 0 < sign true * r ∧ 0 < sign false * r := by
    simp [sign, hr, hr.le]
  have ht (r : ℝ) (hr : 0 < r) : sign true * r = |r| := by simp [sign, abs_of_pos hr]
  have hf (r : ℝ) (hr : r < 0) : sign false * r = |r| := by simp [sign, abs_of_neg hr]
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rcases lt_trichotomy v 0 with hv | rfl | hv
    · simp [(h2 u hu).1, (h2 v hv).1, hf u hu, hf v hv]
    · simp
    · simp [(h2 u hu).1, (h1 v hv).2, hf u hu, ht v hv]
  · simp
  · rcases lt_trichotomy v 0 with hv | rfl | hv
    · simp [(h1 u hu).2, (h2 v hv).1, ht u hu, hf v hv]
    · simp
    · simp [(h1 u hu).2, (h1 v hv).2, ht u hu, ht v hv]

theorem sum_early (E : Axes N) (x : Site) (t : ℝ) (H : SpinConfiguration N → ℝ≥0∞)
    (σ : SpinConfiguration N) : ∑ b, ∑ c, early E x t H b c σ =
      (ahead E x t).indicator (fun η => H (swirlAt E x t η)) (cover E σ) := by
  classical
  unfold early
  rw [sum_sign fun u v => 0 < u * Real.cos t - v * Real.sin t, Set.indicator_apply]
  simp only [ahead, Set.mem_ofPred_eq, amplitude_p_cover, amplitude_q_cover]
  rfl

theorem measurable_late (E : Axes N) (x : Site) (t : ℝ) (hH : Measurable H) (b c : Bool) :
    Measurable (late E x t H b c) := by
  have hp := (measurable_coordinate E.p x).const_mul (sign b)
  have hq := (measurable_coordinate E.q x).const_mul (sign c)
  exact Measurable.ite ((measurableSet_lt measurable_const hp).inter
    ((measurableSet_lt measurable_const hq).inter
      (measurableSet_lt measurable_const ((hq.mul_const _).sub (hp.mul_const _)))))
    (hH.comp (continuous_cover E).measurable) measurable_const

theorem measurable_twistWeight (β : ℝ) (E : Axes N) (x : Site) (t : ℝ) :
    Measurable (twistWeight β E x t) := by
  have h : twistWeight β E x t = _ := funext (twistWeight_eq β E x t)
  rw [h]
  have hp := measurable_coordinate E.p
  have hq := measurable_coordinate E.q
  have hs (v : SpinSpace N) : Measurable fun σ : SpinConfiguration N =>
      β * ∑ y ∈ adjacent x, coordinate v σ y :=
    (Finset.measurable_fun_sum _ fun y _ => measurable_coordinate v y).const_mul β
  exact ((((((hp x).mul_const _).add ((hq x).mul_const _)).sub (hp x)).mul (hs _))).add
    (((((hq x).mul_const _).sub ((hp x).mul_const _)).sub (hq x)).mul (hs _))

/-- The later parts at painted signs. -/
theorem sum_late_paint (β : ℝ) (E : Axes N) (x : Site) (t : ℝ) (H : SpinConfiguration N → ℝ≥0∞)
    (σ : SpinConfiguration N) (ω ζ : Site → Bool) :
    (∑ b, ∑ c, late E x t H b c (paint E ω ζ (cover E σ)) * ENNReal.ofReal (Real.exp
        (twistWeight β E x (sign b * sign c * t) (paint E ω ζ (cover E σ))))) =
      (behind E x t).indicator H (cover E σ) *
        (ENNReal.ofReal (Real.exp ((amplitude E.p σ x * Real.cos t + amplitude E.q σ x * Real.sin t -
          amplitude E.p σ x) * torque β 0 (amplitude E.p σ) x ω)) *
        ENNReal.ofReal (Real.exp ((amplitude E.q σ x * Real.cos t - amplitude E.p σ x * Real.sin t -
          amplitude E.q σ x) * torque β 0 (amplitude E.q σ) x ζ))) := by
  have hp := coordinate_p_paint E ω ζ σ
  have hq := coordinate_q_paint E ω ζ σ
  have hc : cover E (paint E ω ζ (cover E σ)) = cover E σ := by rw [cover_paint, cover_cover]
  set P := amplitude E.p σ
  set Q := amplitude E.q σ
  have hP : 0 ≤ P x := abs_nonneg _
  have hQ : 0 ≤ Q x := abs_nonneg _
  have hw : ∀ b c : Bool, late E x t H b c (paint E ω ζ (cover E σ)) * ENNReal.ofReal (Real.exp
      (twistWeight β E x (sign b * sign c * t) (paint E ω ζ (cover E σ)))) =
      if b = ω x ∧ c = ζ x then (behind E x t).indicator H (cover E σ) *
        (ENNReal.ofReal (Real.exp ((P x * Real.cos t + Q x * Real.sin t - P x) *
          torque β 0 P x ω)) * ENNReal.ofReal (Real.exp ((Q x * Real.cos t - P x * Real.sin t -
            Q x) * torque β 0 Q x ζ))) else 0 := by
    intro b c
    have hl : late E x t H b c (paint E ω ζ (cover E σ)) =
        if b = ω x ∧ c = ζ x then (behind E x t).indicator H (cover E σ) else 0 := by
      unfold late
      rw [hp, hq, hc]
      simp only [tinted]
      rcases hP.eq_or_lt with h0 | h0
      · have h1 : cover E σ ∉ behind E x t := fun h => by
          have := h.1
          rw [amplitude_p_cover] at this
          exact this.ne h0
        simp [← h0, Set.indicator_of_notMem h1]
      rcases hQ.eq_or_lt with h0' | h0'
      · have h1 : cover E σ ∉ behind E x t := fun h => by
          have := h.2.1
          rw [amplitude_q_cover] at this
          exact this.ne h0'
        simp [← h0', Set.indicator_of_notMem h1]
      simp only [sign_mul_pos h0, sign_mul_pos h0']
      by_cases hb : b = ω x ∧ c = ζ x
      · obtain ⟨rfl, rfl⟩ := hb
        have h2 (d : Bool) (r : ℝ) : sign d * (sign d * r) = r := by
          rw [← mul_assoc, ← sq, sign_sq, one_mul]
        classical
        rw [Set.indicator_apply]
        simp only [behind, Set.mem_ofPred_eq, amplitude_p_cover, amplitude_q_cover, h2, true_and,
          and_self, ite_true]
        refine if_congr ?_ rfl rfl
        exact ⟨fun h => ⟨h0, h0', h⟩, fun h => h.2.2⟩
      · rw [ite_eq_right hb, ite_eq_right fun h => hb ⟨h.1, h.2.1⟩]
    rw [hl]
    by_cases hb : b = ω x ∧ c = ζ x
    · obtain ⟨rfl, rfl⟩ := hb
      rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add]
      refine congrArg (fun r => _ * ENNReal.ofReal (Real.exp r)) ?_
      have h1 : Real.cos (sign (ω x) * sign (ζ x) * t) = Real.cos t := by
        cases ω x <;> cases ζ x <;> simp [sign]
      have h2 : Real.sin (sign (ω x) * sign (ζ x) * t) = sign (ω x) * sign (ζ x) * Real.sin t := by
        cases ω x <;> cases ζ x <;> simp [sign]
      have hs1 := sign_sq (ω x)
      have hs2 := sign_sq (ζ x)
      rw [twistWeight_eq, hp, hq, h1, h2]
      simp only [tinted, torque, zero_add]
      have h3 (τ : Site → Bool) (A : Site → ℝ) : ∑ z ∈ adjacent x, A z * sign (τ z) =
          ∑ z ∈ adjacent x, sign (τ z) * A z := Finset.sum_congr rfl fun z _ => mul_comm _ _
      rw [h3, h3]
      linear_combination (sign (ω x) * Q x * Real.sin t * (β * ∑ z ∈ adjacent x, sign (ω z) * P z)) *
        hs2 - (sign (ζ x) * P x * Real.sin t * (β * ∑ z ∈ adjacent x, sign (ζ z) * Q z)) * hs1
    · rw [ite_eq_right hb, ite_eq_right hb, zero_mul]
  simp only [hw]
  cases ω x <;> cases ζ x <;> simp

theorem measurable_back (hβ : 0 ≤ β) (E : Axes N) (x : Site) (t : ℝ) :
    Measurable (back β E x t) := by
  have hp := measurable_height_abs E.p x
  have hq := measurable_height_abs E.q x
  exact (measurable_tilt hβ (Local.axisP E) x measurable_id ((hp.mul_const _).add (hq.mul_const _))).mul
    (measurable_tilt hβ (Local.axisQ E) x measurable_id ((hq.mul_const _).sub (hp.mul_const _)))

/-- The law of the environment is quasi-invariant under the rotation of one spin
inside the quadrant. -/
theorem lintegral_ahead (hβ : 0 ≤ β) (hg : IsGibbsState β ν) (hd : Disintegrates β 0 E ν)
    (x : Site) (hs : 0 ≤ Real.sin t) (hc : 0 < Real.cos t) (hH : Measurable H) :
    ∫⁻ η, (ahead E x t).indicator (fun η => H (swirlAt E x t η)) η ∂(shade E ν).toMeasure =
      ∫⁻ η, (behind E x t).indicator (fun η => H η * ENNReal.ofReal (back β E x t η)) η
        ∂(shade E ν).toMeasure := by
  let F (σ : SpinConfiguration N) : ℝ≥0∞ := ∑ b, ∑ c, late E x t H b c σ *
    ENNReal.ofReal (Real.exp (twistWeight β E x (sign b * sign c * t) σ))
  have hm (b c : Bool) : Measurable fun σ : SpinConfiguration N => late E x t H b c σ *
      ENNReal.ofReal (Real.exp (twistWeight β E x (sign b * sign c * t) σ)) :=
    (measurable_late E x t hH b c).mul
      (Real.measurable_exp.comp (measurable_twistWeight β E x _)).ennreal_ofReal
  have hF : Measurable F := Finset.measurable_fun_sum _ fun b _ =>
    Finset.measurable_fun_sum _ fun c _ => hm b c
  have hL : Measurable fun η : SpinConfiguration N =>
      (ahead E x t).indicator (fun η => H (swirlAt E x t η)) η :=
    (hH.comp (measurable_swirlAt E x t)).indicator (measurableSet_ahead E x t)
  have hcov := (continuous_cover E).measurable
  have h1 : ∫⁻ η, (ahead E x t).indicator (fun η => H (swirlAt E x t η)) η
      ∂(shade E ν).toMeasure = ∫⁻ σ, F σ ∂ν.toMeasure := by
    rw [shade, ProbabilityMeasure.toMeasure_map, lintegral_map hL hcov]
    simp only [← sum_early, ← late_swirlAt hs hc]
    have h2 (b c : Bool) : Measurable fun σ : SpinConfiguration N =>
        late E x t H b c (swirlAt E x (sign b * sign c * t) σ) :=
      (measurable_late E x t hH b c).comp (measurable_swirlAt E x _)
    rw [lintegral_finsetSum _ fun b _ => Finset.measurable_fun_sum _ fun c _ => h2 b c,
      lintegral_finsetSum _ fun b _ => Finset.measurable_fun_sum _ fun c _ => hm b c]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [lintegral_finsetSum _ fun c _ => h2 b c, lintegral_finsetSum _ fun c _ => hm b c]
    exact Finset.sum_congr rfl fun c _ =>
      lintegral_swirlAt hg E x _ (measurable_late E x t hH b c)
  have he (r : ℝ) (a : Site → ℝ) : ∫⁻ ω, ENNReal.ofReal (Real.exp (r * torque β 0 a x ω))
      ∂(Frozen.law β 0 a).toMeasure =
        ENNReal.ofReal (∫ ω, Real.exp (r * torque β 0 a x ω) ∂(Frozen.law β 0 a).toMeasure) :=
    (ofReal_integral_eq_lintegral_ofReal (integrable_law β 0 a (continuous_weight β a x r))
      (.of_forall fun ω => (Real.exp_pos _).le)).symm
  have hme (r : ℝ) (a : Site → ℝ) : Measurable fun ω : Site → Bool =>
      ENNReal.ofReal (Real.exp (r * torque β 0 a x ω)) :=
    (continuous_weight β a x r).measurable.ennreal_ofReal
  have h3 (σ : SpinConfiguration N) : ∫⁻ ω, ∫⁻ ζ, F (paint E ω ζ (cover E σ))
      ∂(Frozen.law β 0 (amplitude E.q σ)).toMeasure ∂(Frozen.law β 0 (amplitude E.p σ)).toMeasure =
        (behind E x t).indicator (fun η => H η * ENNReal.ofReal (back β E x t η)) (cover E σ) := by
    simp only [F, sum_late_paint]
    have h4 (ω : Site → Bool) := lintegral_const_mul ((behind E x t).indicator H (cover E σ))
      ((hme (amplitude E.q σ x * Real.cos t - amplitude E.p σ x * Real.sin t - amplitude E.q σ x)
        (amplitude E.q σ)).const_mul (ENNReal.ofReal (Real.exp ((amplitude E.p σ x * Real.cos t +
          amplitude E.q σ x * Real.sin t - amplitude E.p σ x) *
            torque β 0 (amplitude E.p σ) x ω)))) (μ := (Frozen.law β 0 (amplitude E.q σ)).toMeasure)
    simp only [h4, lintegral_const_mul _ (hme _ _), he]
    rw [lintegral_const_mul _ ((hme _ _).mul_const _), lintegral_mul_const _ (hme _ _), he]
    by_cases hb : cover E σ ∈ behind E x t
    · rw [Set.indicator_of_mem hb, Set.indicator_of_mem hb, back, amplitude_p_cover,
        amplitude_q_cover, ← ENNReal.ofReal_mul (integral_nonneg fun ω => (Real.exp_pos _).le)]
      rfl
    · rw [Set.indicator_of_notMem hb, Set.indicator_of_notMem hb, zero_mul]
  rw [h1, lintegral_quench hβ hd hF]
  simp only [h3]
  have hR : Measurable fun η : SpinConfiguration N =>
      (behind E x t).indicator (fun η => H η * ENNReal.ofReal (back β E x t η)) η :=
    (hH.mul (measurable_back hβ E x t).ennreal_ofReal).indicator (measurableSet_behind E x t)
  rw [shade, ProbabilityMeasure.toMeasure_map, lintegral_map hR hcov]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
