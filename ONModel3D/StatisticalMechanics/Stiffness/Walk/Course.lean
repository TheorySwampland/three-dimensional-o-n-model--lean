module

public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Reach
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Former
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The course of one stay in an inner environment. The weight of the stay is one at
the start, vanishes at the end of the quadrant, and falls at the total rate of
the jumps, continuity/road.md section 4. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open MeasureTheory Function Set ProbabilityTheory Filter
open Color hiding climb
open Mark (Axes)
open Directional (adjacent)
open scoped ENNReal Topology

variable {N : ℕ+} {β : ℝ} {E : Axes N} {x y : Site} {θ : ℝ} {η : SpinConfiguration N}
  {K : State N → ℝ≥0∞}

theorem swirlAt_zero (E : Axes N) (x : Site) (η : SpinConfiguration N) : swirlAt E x 0 η = η := by
  rw [swirlAt, swirl_zero, update_eq_self]

/-- The coordinate on the first axis during a stay. -/
def level (E : Axes N) (x : Site) (η : SpinConfiguration N) (θ : ℝ) : ℝ :=
  amplitude E.p η x * Real.cos θ - amplitude E.q η x * Real.sin θ

/-- The ratio of the partition functions during a stay, over the initial mean sign. -/
def gain (β : ℝ) (E : Axes N) (x : Site) (η : SpinConfiguration N) (θ : ℝ) : ℝ :=
  tilt β (amplitude E.p η) x (level E x η θ) / magnet β 0 (amplitude E.p η) x

/-- The probability that a stay lasts longer than θ. -/
def fade (β : ℝ) (E : Axes N) (x : Site) (η : SpinConfiguration N) (θ : ℝ) : ℝ :=
  climb β (amplitude E.p η) x (level E x η θ) / magnet β 0 (amplitude E.p η) x

theorem level_zero (E : Axes N) (x : Site) (η : SpinConfiguration N) :
    level E x η 0 = amplitude E.p η x := by simp [level]

theorem ahead_iff (h : η ∈ inner β E) (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    η ∈ ahead E x θ ↔ θ < rest E x η := by
  have h1 := inner_amplitude h x
  rw [rest, ← sub_pos_iff h1.2 hθ]
  exact ⟨fun h => h.2.2, fun h => ⟨h1.1, h1.2, h⟩⟩

theorem rest_lt (E : Axes N) (x : Site) (η : SpinConfiguration N) : rest E x η < Real.pi / 2 :=
  Real.arctan_lt_pi_div_two _

theorem rest_pos (h : η ∈ inner β E) (x : Site) : 0 < rest E x η :=
  Real.arctan_pos.mpr (div_pos (inner_amplitude h x).1 (inner_amplitude h x).2)

section During

variable (hβ : 0 < β) (h : η ∈ inner β E) (hθ : θ ∈ Ico 0 (rest E x η))
include hβ h hθ

theorem during : swirlAt E x θ η ∈ inner β E ∧
    amplitude E.p (swirlAt E x θ η) = update (amplitude E.p η) x (level E x η θ) ∧
      0 < level E x η θ ∧ amplitude E.q (swirlAt E x θ η) x =
        amplitude E.p η x * Real.sin θ + amplitude E.q η x * Real.cos θ := by
  rcases hθ.1.eq_or_lt with h0 | h0
  · subst h0
    rw [swirlAt_zero, level_zero, update_eq_self]
    exact ⟨h, rfl, (inner_amplitude h x).1, by simp⟩
  · have hq : θ ∈ Ioo 0 (Real.pi / 2) := ⟨h0, hθ.2.trans (rest_lt E x η)⟩
    have ha := (ahead_iff h hq).mpr hθ.2
    have hc := covered_of_inner h
    refine ⟨inner_forward hβ h hq ha, amplitude_p_forward hc ha.2.2.le, ha.2.2, ?_⟩
    rw [amplitude_q_forward hc (forward_nonneg hq ha), update_self]

omit hβ hθ in
theorem gain_pos : 0 < gain β E x η θ := div_pos (tilt_pos _ _ _ _) (h x).2.2.1

theorem fade_eq : fade β E x η θ =
    gain β E x η θ * magnet β 0 (amplitude E.p (swirlAt E x θ η)) x := by
  have h1 := during hβ h hθ
  rw [fade, climb_eq hβ.le (amplitude_nonneg' _ _) x h1.2.2.1.le, gain, h1.2.1]
  ring

theorem hasDerivAt_fade : HasDerivAt (fade β E x η)
    (-(amplitude E.q (swirlAt E x θ η) x * gain β E x η θ *
      pressure β (amplitude E.p (swirlAt E x θ η)) x)) θ := by
  have h1 := during hβ h hθ
  have h2 : HasDerivAt (level E x η) (amplitude E.p η x * -Real.sin θ -
      amplitude E.q η x * Real.cos θ) θ :=
    ((Real.hasDerivAt_cos θ).const_mul _).sub ((Real.hasDerivAt_sin θ).const_mul _)
  have h3 := (hasDerivAt_climb hβ.le (amplitude_nonneg' E.p η) x h1.2.2.1.le).comp θ h2
  refine (h3.div_const (magnet β 0 (amplitude E.p η) x)).congr_deriv ?_
  rw [h1.2.1, h1.2.2.2, gain]
  ring

end During

theorem fade_zero (h : η ∈ inner β E) (x : Site) : fade β E x η 0 = 1 := by
  rw [fade, level_zero, climb_self, div_self (h x).2.2.1.ne']

theorem tendsto_fade (hβ : 0 ≤ β) (h : η ∈ inner β E) (x : Site) :
    Tendsto (fade β E x η) (𝓝[<] (rest E x η)) (𝓝 0) := by
  have hl : Continuous (level E x η) := (continuous_const.mul Real.continuous_cos).sub
    (continuous_const.mul Real.continuous_sin)
  have hc : Continuous (fade β E x η) := ((continuous_climb β _ x).comp hl).div_const _
  have h0 : fade β E x η (rest E x η) = 0 := by
    have h1 : level E x η (rest E x η) = 0 := sub_at_end (inner_amplitude h x).2
    rw [fade, h1, climb_zero hβ (amplitude_nonneg' _ _), zero_div]
  exact h0 ▸ (hc.tendsto _).mono_left nhdsWithin_le_nhds

/-- The mean over the end of a stay as an integral over its length. -/
theorem act_hold_eq (hβ : 0 ≤ β) (h : η ∈ inner β E) (hK : Measurable K) :
    act (hold β E) K (x, η) = ∫⁻ θ in Ioo 0 (rest E x η),
      ENNReal.ofReal (gain β E x η θ) * K (x, swirlAt E x θ η) := by
  rw [act, lintegral_hold hβ E _ hK, ← lintegral_indicator measurableSet_Ioo,
    ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun θ => ?_
  dsimp only
  rw [cover_of_mem (covered_of_inner h)]
  by_cases h1 : θ ∈ Ioo 0 (Real.pi / 2)
  · rw [indicator_of_mem h1]
    by_cases h2 : θ < rest E x η
    · rw [indicator_of_mem (show θ ∈ Ioo 0 (rest E x η) from ⟨h1.1, h2⟩), density,
        indicator_of_mem ((ahead_iff h h1).mpr h2)]
      rfl
    · rw [indicator_of_notMem fun h3 : θ ∈ Ioo 0 (rest E x η) => h2 h3.2, density,
        indicator_of_notMem fun h3 => h2 ((ahead_iff h h1).mp h3), zero_mul]
  · rw [indicator_of_notMem h1, indicator_of_notMem fun h3 : θ ∈ Ioo 0 (rest E x η) =>
      h1 ⟨h3.1, h3.2.trans (rest_lt E x η)⟩]

theorem measurable_gain (hβ : 0 ≤ β) (E : Axes N) (x : Site) (η : SpinConfiguration N) :
    Measurable (gain β E x η) := by
  have hl : Measurable (level E x η) := ((continuous_const.mul Real.continuous_cos).sub
    (continuous_const.mul Real.continuous_sin)).measurable
  have h := measurable_tilt hβ (Local.axisP E) x (measurable_const : Measurable fun _ : ℝ => η) hl
  exact h.div_const _

theorem measurable_along (E : Axes N) (x : Site) (η : SpinConfiguration N) :
    Measurable fun θ => swirlAt E x θ η := by
  have h1 : Continuous fun θ : ℝ => (θ, η) := continuous_id.prodMk continuous_const
  have h2 := (continuous_swirlAt E x).comp h1
  exact h2.measurable

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
