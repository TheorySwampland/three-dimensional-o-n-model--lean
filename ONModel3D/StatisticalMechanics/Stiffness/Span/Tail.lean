module

public import ONModel3D.StatisticalMechanics.Stiffness.Span.Good
public import ONModel3D.StatisticalMechanics.Stiffness.Span.Reading
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The joint tail of the weights at distant sites, continuity/span.md (1). At a
good site the weight is at most a multiple of exp (0.98 s), so all weights can
exceed exp s only if no site is good. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span

open MeasureTheory
open Color (amplitude height shade cover)
open Mark (Axes)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped InnerProductSpace

variable {N : ℕ+} {β s : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)} {n J : ℕ}
  {i : Site} {σ : SpinConfiguration N}

/-- All heights of both colours are positive in almost every environment. -/
def IsPositive (β : ℝ) (E : Axes N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ᵐ η ∂(shade E ν).toMeasure, ∀ z,
    0 < height β 0 (amplitude E.p η) z ∧ 0 < height β 0 (amplitude E.q η) z

/-- The constant of the weight at a good site. -/
def scaleFactor (β : ℝ) (n : ℕ) : ℝ :=
  3 + 3 * (box (2 * n)).card / β + 9 * n * (box margin).card / β

theorem scaleFactor_pos (hβ : 0 < β) (n : ℕ) : 0 < scaleFactor β n := by
  rw [scaleFactor]
  positivity

/-- The weight of a good site of an environment. -/
theorem cost_le_of_good (hβ : 0 < β) (hs : 0 < s) (hn : n = 771 * (2 * J + 1))
    (hσ : ∀ z, 0 < height β 0 (amplitude E.p σ) z ∧ 0 < height β 0 (amplitude E.q σ) z)
    (h : Stem.Good β E (1 / 200) J (6 * n) (7 * n) s i σ) :
    cost β E n i σ ≤ scaleFactor β n * Real.exp (peak n (-Real.log (Real.tanh β)) s) := by
  obtain ⟨h1, h2⟩ := h
  have he (z : Site) : Stem.expense E s σ z =
      2 / s * (-Real.log (amplitude E.p σ z) + -Real.log (amplitude E.q σ z)) := by
    rw [Stem.expense, Stem.toll, Stem.toll]
    ring
  refine weight_le hβ (tanh_cost_nonneg hβ) hs hn (fun z => (hσ z).1) (fun z => (hσ z).2)
    (falls_height hβ (amplitude_mem_p E σ) fun z => (hσ z).1)
    (falls_height hβ (amplitude_mem_q E σ) fun z => (hσ z).2) ?_ fun u hu => ?_
  · simp only [he, ← Finset.mul_sum] at h1
    rw [div_mul_eq_mul_div, div_le_iff₀ hs] at h1
    linarith only [h1]
  · have h3 := h2 u hu
    simp only [he, ← Finset.mul_sum] at h3
    rw [Stem.need, Stem.depth, Stem.depth, div_le_iff₀ hs, add_mul, div_mul_eq_mul_div,
      div_mul_cancel₀ _ hs.ne'] at h3
    rw [← Finset.mul_sum]
    linarith only [h3]

/-- continuity/span.md (1), for the scale given by the radius J. -/
theorem jointTail (hβ : 0 < β) (hp : IsPositive β E ν) (hn : n = 771 * (2 * J + 1))
    (h : ∀ (H K l : ℕ) (D : ℝ), ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s →
      ∀ c : Fin l → Site, (∀ i j, i ≠ j → s - D ≤ dist (c i) (c j)) →
        ν.toMeasure.real {σ | ∀ i, ¬ Stem.Good β E (1 / 200) J H K s (c i) σ} ≤
          Real.exp (-(19 / 10 * l * s))) : HasJointTail β E ν n := by
  intro l
  obtain ⟨s₀, hs₀, h0⟩ := h (6 * n) (7 * n) l 0
  let c := -Real.log (Real.tanh β)
  let t₁ := 50 * (Real.log (scaleFactor β n) + (14 * n + 1) * c)
  let T := max s₀ t₁
  have hT : 0 < T := hs₀.trans_le (le_max_left _ _)
  refine ⟨Real.exp (9 / 5 * l * T), fun s hs i hi => ?_⟩
  have hs0 : 0 < s := by linarith only [hs]
  have hlog : 0 ≤ Real.log s := Real.log_nonneg (by linarith only [hs])
  have hsp : s ^ (-(9 / 5 * l) : ℝ) = Real.exp (-(9 / 5 * l * Real.log s)) := by
    rw [Real.rpow_def_of_pos hs0]
    exact congrArg _ (by ring)
  rw [hsp, ← Real.exp_add]
  by_cases hc : Real.log s < T
  · refine measureReal_le_one.trans (Real.one_le_exp ?_)
    have := mul_le_mul_of_nonneg_left hc.le (by positivity : (0:ℝ) ≤ 9 / 5 * l)
    linarith only [this]
  · have hc := not_lt.mp hc
    have ht : 0 < Real.log s := hT.trans_le hc
    have hm : MeasurableSet {η | ∀ j, s < cost β E n (i j) η} := by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun j =>
        measurableSet_lt measurable_const (measurable_cost hβ.le E (by omega) (i j))
    rw [real_shade hm]
    have h1 := h0 (Real.log s) ((le_max_left _ _).trans hc) i fun j k hjk => by
      rw [sub_zero]
      exact hi j k hjk
    refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)).trans
      (h1.trans (Real.exp_le_exp.mpr ?_))
    · filter_upwards [ae_cover hp] with σ hσ hA j hg
      simp only [Color.amplitude_p_cover, Color.amplitude_q_cover] at hσ
      have h2 : s < cost β E n (i j) σ := by
        have := hA j
        rwa [cost_cover] at this
      have h3 := cost_le_of_good hβ ht hn hσ hg
      refine absurd (h2.trans_le h3) (not_lt.mpr ?_)
      rw [← Real.exp_log (scaleFactor_pos hβ n), ← Real.exp_add]
      refine (Real.exp_le_exp.mpr ?_).trans_eq (Real.exp_log hs0)
      have h4 : t₁ ≤ Real.log s := (le_max_right _ _).trans hc
      rw [peak]
      change 50 * (Real.log (scaleFactor β n) + (14 * n + 1) * c) ≤ Real.log s at h4
      change _ + (_ + (14 * n + 1) * c) ≤ _
      linarith only [h4]
    · have h5 : 0 ≤ (l:ℝ) * Real.log s := by positivity
      have h6 : 0 ≤ 9 / 5 * l * T := by positivity
      linarith only [h5, h6]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span
end
