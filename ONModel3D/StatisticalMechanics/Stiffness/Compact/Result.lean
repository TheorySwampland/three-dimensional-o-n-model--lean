module

public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Statement
import ONModel3D.StatisticalMechanics.Stiffness.Color.Environment
import ONModel3D.StatisticalMechanics.Stiffness.Retain.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The inputs of the spatial compactness which come from the retained set. The
representatives and the weights of the detours depend on the environment only, so
the estimates under the law of the environment hold in the phase itself. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact

open MeasureTheory Set
open Color
open Mark (Axes)
open Retain (HasRetainedSet obstacle)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped InnerProductSpace ENNReal

variable {N : ℕ+} {β t : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The representative of a site in the environment of a configuration. -/
def agent (β : ℝ) (E : Axes N) (t : ℝ) (σ : SpinConfiguration N) (x : Site) : Site :=
  Retain.agent (obstacle β E t σ σ) x

/-- The weight of the detour at a bond in the environment of a configuration. -/
def price (β : ℝ) (E : Axes N) (t : ℝ) (e : LatticeBond) (σ : SpinConfiguration N) : ℝ :=
  Retain.weight (obstacle β E t σ σ) e

theorem obstacle_cover (β : ℝ) (E : Axes N) (t : ℝ) (σ : SpinConfiguration N) :
    obstacle β E t (cover E σ) (cover E σ) = obstacle β E t σ σ := by
  rw [obstacle, obstacle, Retain.low, Retain.low, amplitude_p_cover, amplitude_q_cover]

theorem energy_cover (β : ℝ) (E : Axes N) (σ : SpinConfiguration N) (u : Site → ℝ) :
    Retain.energy β E (cover E σ) u = Retain.energy β E σ u := by
  simp only [Retain.energy, Retain.conductance, amplitude_p_cover, amplitude_q_cover]

/-- An event of the environment has at most its probability under the law of the environment. -/
theorem real_cover_le (E : Axes N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (A : Set (SpinConfiguration N)) :
    ν.toMeasure.real {σ | cover E σ ∈ A} ≤ (shade E ν).toMeasure.real A := by
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  rw [shade, ProbabilityMeasure.toMeasure_map]
  exact Measure.le_map_apply (continuous_cover E).aemeasurable A

theorem ae_cover {P : SpinConfiguration N → Prop} (h : ∀ᵐ η ∂(shade E ν).toMeasure, P η) :
    ∀ᵐ σ ∂ν.toMeasure, P (cover E σ) := by
  rw [shade, ProbabilityMeasure.toMeasure_map] at h
  exact ae_of_ae_map (continuous_cover E).aemeasurable h

theorem one_le_weight (D : Set Site) (e : LatticeBond) : 1 ≤ Retain.weight D e := by
  have h : (1:ℝ) ≤ (2 * (Retain.reach D e.1 : ℝ) + 5) ^ 6 := one_le_pow₀ (by
    linarith [(Nat.cast_nonneg (Retain.reach D e.1) : (0:ℝ) ≤ _)])
  rw [Retain.weight]
  linarith

/-- The representatives of the retained set, continuity/road.md (9) and (11). -/
theorem represents (h : HasRetainedSet β E ν t) :
    Represents β E ν (agent β E t) (price β E t) where
  measurable x y := h.stationary.measurable_agent x (MeasurableSet.singleton y)
  measurable_weight e := (h.stationary.measurable_weight e).aestronglyMeasurable
  one_le e := .of_forall fun σ => one_le_weight _ e
  tail := by
    obtain ⟨C, c, hc, hn⟩ := h.near
    refine ⟨c, C, hc, fun x l => ?_⟩
    refine le_trans (measureReal_mono fun σ hσ => ?_) ((real_cover_le E ν _).trans (hn x l))
    refine ⟨x, .inl rfl, ?_⟩
    rw [obstacle_cover, dist_comm]
    exact hσ
  weight q := by
    obtain ⟨C, hC⟩ := h.moment q
    refine ⟨max C 0, fun e => ?_⟩
    have hm : Measurable fun σ => price β E t e σ ^ q :=
      (h.stationary.measurable_weight e).pow_const q
    have h0 (σ : SpinConfiguration N) : 0 ≤ price β E t e σ ^ q :=
      pow_nonneg (zero_le_one.trans (one_le_weight _ e)) q
    have h1 : ∫⁻ σ, ENNReal.ofReal (price β E t e σ ^ q) ∂ν.toMeasure ≤
        ENNReal.ofReal (max C 0) := by
      refine le_trans (le_of_eq ?_) ((hC e).trans (ENNReal.ofReal_le_ofReal (le_max_left C 0)))
      change _ = ∫⁻ η, ENNReal.ofReal (price β E t e η ^ q) ∂(shade E ν).toMeasure
      rw [shade, ProbabilityMeasure.toMeasure_map,
        lintegral_map hm.ennreal_ofReal (continuous_cover E).measurable]
      exact lintegral_congr fun σ => by rw [price, price, obstacle_cover]
    have h2 : Integrable (fun σ => price β E t e σ ^ q) ν.toMeasure :=
      ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall h0)).mpr
        (h1.trans_lt ENNReal.ofReal_lt_top)⟩
    refine ⟨h2, (ENNReal.ofReal_le_ofReal_iff (le_max_right C 0)).mp ?_⟩
    rwa [ofReal_integral_eq_lintegral_ofReal h2 (.of_forall h0)]
  gradient := by
    obtain ⟨C, hC⟩ := h.detour
    refine ⟨C, ?_⟩
    filter_upwards [ae_cover hC] with σ hσ u
    have h1 := hσ u
    rw [obstacle_cover, energy_cover] at h1
    exact h1

/-- A phase has representatives at every small threshold. -/
theorem exists_represents (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t, 0 < t → t ≤ t₀ → Represents β E ν (agent β E t) (price β E t) := by
  obtain ⟨t₀, h0, h⟩ := Retain.exists_retained hβ hν ha
  exact ⟨t₀, h0, fun t ht htt => represents (h t ht htt)⟩

theorem exists_small {C c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ s, 0 < s → s ≤ r → C * s ^ c ≤ ε := by
  have h1 : 0 < ε / (|C| + 1) := by positivity
  refine ⟨(ε / (|C| + 1)) ^ c⁻¹, Real.rpow_pos_of_pos h1 _, fun s hs hsr => ?_⟩
  have h2 : s ^ c ≤ ε / (|C| + 1) := by
    refine (Real.rpow_le_rpow hs.le hsr hc.le).trans_eq ?_
    rw [← Real.rpow_mul h1.le, inv_mul_cancel₀ hc.ne', Real.rpow_one]
  have h3 : 0 ≤ s ^ c := Real.rpow_nonneg hs.le c
  calc C * s ^ c ≤ (|C| + 1) * s ^ c := by
        refine mul_le_mul_of_nonneg_right ?_ h3
        linarith [le_abs_self C]
    _ ≤ (|C| + 1) * (ε / (|C| + 1)) := by gcongr
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Small heights are rare, uniformly in the site. -/
theorem lowerTail (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) : LowerTail β E ν := by
  obtain ⟨⟨C₁, c₁, hc₁, _, h₁⟩, C₂, c₂, hc₂, _, h₂⟩ := Retain.hasPowerTail hβ hν ha
  intro ε hε
  obtain ⟨r₁, hr₁, k₁⟩ := exists_small (C := C₁) hc₁ (half_pos hε)
  obtain ⟨r₂, hr₂, k₂⟩ := exists_small (C := C₂) hc₂ (half_pos hε)
  let s := min r₁ r₂
  have hs : 0 < s := lt_min hr₁ hr₂
  refine ⟨s / 2, half_pos hs, fun x => ?_⟩
  refine (measureReal_mono (s₂ := {σ | cover E σ ∈ {η | height β 0 (amplitude E.p η) x < s}} ∪
    {σ | cover E σ ∈ {η | height β 0 (amplitude E.q η) x < s}}) fun σ hσ => ?_).trans
      ((measureReal_union_le _ _).trans ((add_le_add
        (((real_cover_le E ν _).trans (h₁ x s hs)).trans (k₁ s hs (min_le_left _ _)))
        (((real_cover_le E ν _).trans (h₂ x s hs)).trans (k₂ s hs (min_le_right _ _)))).trans_eq
          (add_halves ε)))
  have h3 : s / 2 < s := half_lt_self hs
  simp only [mem_union, mem_ofPred_eq, amplitude_p_cover, amplitude_q_cover]
  exact hσ.imp (fun h => h.trans_lt h3) fun h => h.trans_lt h3

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact
end
