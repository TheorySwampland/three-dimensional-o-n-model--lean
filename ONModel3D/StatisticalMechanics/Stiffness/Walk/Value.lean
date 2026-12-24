module

public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Ride
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Weigh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The mean value at the start of a path. It is at most the mean value at the first
time outside a set, and the loss before this time. The number of the visits has
a finite mean, so nothing remains after many steps, continuity/road.md section 5. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open MeasureTheory Function Set ProbabilityTheory Filter
open Color hiding climb
open Mark (Axes)
open Directional (adjacent)
open scoped ENNReal Topology

variable {N : ℕ+} {β C : ℝ} {E : Axes N} {x y : Site} {η : SpinConfiguration N} {B : Finset Site}
  {A : Set (State N)} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {W r : Site → SpinConfiguration N → ℝ}

theorem speed_le_one (β : ℝ) (E : Axes N) (x : Site) (η : SpinConfiguration N) (hβ : 0 ≤ β) :
    speed β E x η ≤ 1 :=
  (mul_le_of_le_one_left (magnet_nonneg hβ le_rfl (amplitude_nonneg' _ _) x)
    (magnet_le_one _ _ _ _)).trans (magnet_le_one _ _ _ _)

theorem inflow_le (hβ : 0 ≤ β) (E : Axes N) (x : Site) (η : SpinConfiguration N) :
    inflow β E x η ≤ 6 * β := by
  have h1 : pressure β (amplitude E.q η) x ≤ β * 6 := mul_le_mul_of_nonneg_left
    (sum_adjacent_le (fun y => height_le_one β 0 (Local.axisQ E) η y) x) hβ
  have h2 : height β 0 (amplitude E.p η) x ≤ 1 := height_le_one β 0 (Local.axisP E) η x
  refine (mul_le_mul h2 h1 (pressure_nonneg hβ (amplitude_nonneg' _ _) x) zero_le_one).trans ?_
  linarith

/-- The values of a function on states. -/
def value (W : Site → SpinConfiguration N → ℝ) (w : State N) : ℝ≥0∞ := ENNReal.ofReal (W w.1 w.2)

/-- The expected loss during one stay. -/
def loss (β : ℝ) (E : Axes N) (r : Site → SpinConfiguration N → ℝ) : State N → ℝ≥0∞ :=
  act (hold β E) fun w => ENNReal.ofReal (magnet β 0 (amplitude E.p w.2) w.1) *
    ENNReal.ofReal (r w.1 w.2)

theorem measurable_value (hW : ∀ y, Measurable (W y)) : Measurable (value W) :=
  measurable_state fun y => (hW y).ennreal_ofReal

theorem measurable_paid (hβ : 0 ≤ β) (E : Axes N) (hr : ∀ y, Measurable (r y)) :
    Measurable fun w : State N => ENNReal.ofReal (magnet β 0 (amplitude E.p w.2) w.1) *
      ENNReal.ofReal (r w.1 w.2) :=
  measurable_state fun y => (measurable_magnet' hβ (Local.axisP E) y).ennreal_ofReal.mul
    (hr y).ennreal_ofReal

theorem measurable_loss (hβ : 0 ≤ β) (E : Axes N) (hr : ∀ y, Measurable (r y)) :
    Measurable (loss β E r) := measurable_act _ (measurable_paid hβ E hr)

/-- The value at the first exit and the loss on the way, for one step. -/
def leave (hβ : 0 ≤ β) (E : Axes N) (A : Set (State N)) (W r : Site → SpinConfiguration N → ℝ)
    (z : State N) : ℝ≥0∞ := act (step hβ E) (Aᶜ.indicator (value W)) z + loss β E r z

theorem measurable_leave (hβ : 0 ≤ β) (E : Axes N) (hA : MeasurableSet A)
    (hW : ∀ y, Measurable (W y)) (hr : ∀ y, Measurable (r y)) : Measurable (leave hβ E A W r) :=
  (measurable_act _ ((measurable_value hW).indicator hA.compl)).add (measurable_loss hβ E hr)

theorem finite_visits (h : Walks β E ν) (hA : MeasurableSet A) (hAB : ∀ z ∈ A, z.1 ∈ B)
    (hx : x ∈ B) {F : State N → ℝ≥0∞} (hF : Measurable F) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hle : ∀ z, F z ≤ c) :
    ∫⁻ η, ENNReal.ofReal (speed β E x η) * act (green ((step h.nonneg E).restrict hA)) F (x, η)
      ∂(shade E ν).toMeasure ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (h.sum_le hA hAB hx hF)
  have hs {q : Site → SpinConfiguration N → ℝ} {M : ℝ} (hq : ∀ y η, q y η ≤ M) :
      ∑ y ∈ B, ∫⁻ η, ENNReal.ofReal (clock (tick B) E B η) * (ENNReal.ofReal (q y η) *
        F (y, η)) ∂(shade E ν).toMeasure ≠ ∞ := by
    refine ENNReal.sum_ne_top.mpr fun y _ => ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc : ENNReal.ofReal M * c ≠ ∞) ?_
    refine (lintegral_mono fun η => ?_).trans_eq ((lintegral_const _).trans
      (by rw [measure_univ, mul_one]))
    refine (mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr
      (clock_le_one (tick_nonneg B) E B η))).trans ?_
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hq y η)) (hle _)
  exact ENNReal.mul_ne_top (toll_ne_top B) (ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hs fun y η => speed_le_one β E y η h.nonneg),
      hs fun y η => inflow_le h.nonneg E y η⟩)

/-- The mean value at the start is paid by the values at the first exit and the
loss on the way. -/
theorem Walks.value_le (h : Walks β E ν) (hβ : 0 < β)
    (hi : ∀ᵐ η ∂(shade E ν).toMeasure, η ∈ inner β E) (hA : MeasurableSet A)
    (hAB : ∀ z ∈ A, z.1 ∈ B) (hx : x ∈ B) (hb : ∀ z ∈ A, Below β E W r z.1)
    (hW : ∀ y, Measurable (W y)) (hr : ∀ y, Measurable (r y)) (hW0 : ∀ y η, 0 ≤ W y η)
    (hr0 : ∀ y η, 0 ≤ r y η) (hC : ∀ y η, W y η ≤ C) :
    ∫⁻ η, ENNReal.ofReal (speed β E x η) * value W (x, η) ∂(shade E ν).toMeasure ≤
      ∫⁻ η, ENNReal.ofReal (speed β E x η) * Aᶜ.indicator (value W) (x, η)
          ∂(shade E ν).toMeasure +
        ∫⁻ η, ENNReal.ofReal (speed β E x η) * A.indicator
          (act (green ((step h.nonneg E).restrict hA)) (leave h.nonneg E A W r)) (x, η)
            ∂(shade E ν).toMeasure := by
  set Q := (step h.nonneg E).restrict hA with hQ
  have hV := measurable_value hW
  have hY := measurable_leave h.nonneg E hA hW hr
  have hG := hV.indicator hA
  have hs := (measurable_speed h.nonneg E x).ennreal_ofReal
  have hAx : MeasurableSet {η | (x, η) ∈ A} := measurable_prodMk_left hA
  have hstep : ∀ z ∈ within β E, A.indicator (value W) z ≤
      leave h.nonneg E A W r z + act Q (A.indicator (value W)) z := by
    intro z hz
    by_cases ha : z ∈ A
    · have h1 := (hb z ha).le_act hβ hW hr hW0 hr0 (fun η => hC z.1 η) hz
      have h2 : act (step h.nonneg E) (value W) z = act (step h.nonneg E) (A.indicator (value W)) z +
          act (step h.nonneg E) (Aᶜ.indicator (value W)) z := by
        rw [← act_add _ hG]
        exact lintegral_congr fun w => (congrFun (indicator_self_add_compl A (value W)) w).symm
      rw [indicator_of_mem ha, hQ, act_restrict, indicator_indicator, inter_self]
      refine h1.trans (le_of_eq ?_)
      change act (step h.nonneg E) (value W) z + loss β E r z = _
      rw [h2, leave]
      ring
    · rw [indicator_of_notMem ha]
      exact zero_le
  have hiter := le_partialSum_add hY hG (act_restrict_mono_on h.nonneg hA
    fun z hz w _ hw => next_within hβ hz hw) hstep
  have hsplit : ∫⁻ η, ENNReal.ofReal (speed β E x η) * value W (x, η) ∂(shade E ν).toMeasure =
      ∫⁻ η, ENNReal.ofReal (speed β E x η) * Aᶜ.indicator (value W) (x, η)
        ∂(shade E ν).toMeasure +
      ∫⁻ η, ENNReal.ofReal (speed β E x η) * A.indicator (value W) (x, η)
        ∂(shade E ν).toMeasure := by
    have hm : Measurable fun η => ENNReal.ofReal (speed β E x η) *
        Aᶜ.indicator (value W) (x, η) := hs.mul (measurable_section (hV.indicator hA.compl) x)
    rw [← lintegral_add_left hm]
    refine lintegral_congr fun η => ?_
    rw [← mul_add]
    exact congrArg _ (congrFun (indicator_compl_add_self A (value W)) (x, η)).symm
  rw [hsplit]
  refine add_le_add le_rfl ?_
  let rem (n : ℕ) := ∫⁻ η, ENNReal.ofReal (speed β E x η) *
    act (iter Q n) (A.indicator (value W)) (x, η) ∂(shade E ν).toMeasure
  have hrem : Tendsto rem atTop (𝓝 0) := by
    refine ENNReal.tendsto_atTop_zero_of_tsum_ne_top ?_
    have h1 : ∑' n, rem n = ∫⁻ η, ENNReal.ofReal (speed β E x η) *
        act (green Q) (A.indicator (value W)) (x, η) ∂(shade E ν).toMeasure := by
      simp only [act_green, ← ENNReal.tsum_mul_left]
      exact (lintegral_tsum fun n =>
        (hs.mul (measurable_section (measurable_act _ hG) x)).aemeasurable).symm
    rw [h1]
    exact finite_visits h hA hAB hx hG (ENNReal.ofReal_ne_top (r := C)) fun z =>
      (indicator_le_self _ _ _).trans (ENNReal.ofReal_le_ofReal (hC _ _))
  refine ge_of_tendsto' (tendsto_const_nhds.add hrem |>.trans_eq (by rw [add_zero])) fun n => ?_
  have hm : Measurable fun η => ENNReal.ofReal (speed β E x η) *
      act (iter Q n) (A.indicator (value W)) (x, η) :=
    hs.mul (measurable_section (measurable_act _ hG) x)
  rw [← lintegral_add_right _ hm]
  refine lintegral_mono_ae ?_
  filter_upwards [hi] with η hη
  rw [← mul_add]
  gcongr
  by_cases ha : (x, η) ∈ A
  · rw [indicator_of_mem ha (act _ _)]
    refine (hiter n (x, η) hη).trans ?_
    gcongr
    exact sum_iter_le _ _ _ _
  · rw [indicator_of_notMem ha]
    exact zero_le

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
