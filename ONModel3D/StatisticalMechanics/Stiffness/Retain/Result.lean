module

public import ONModel3D.StatisticalMechanics.Stiffness.Retain.Random
public import ONModel3D.StatisticalMechanics.Stiffness.Retain.Tail
import ONModel3D.StatisticalMechanics.Stiffness.Retain.Pair
import ONModel3D.StatisticalMechanics.Stiffness.Retain.Phase
import ONModel3D.StatisticalMechanics.Stiffness.Retain.Detour
import ONModel3D.StatisticalMechanics.Stiffness.Retain.Shift
import ONModel3D.StatisticalMechanics.Stiffness.Retain.Settle
import ONModel3D.StatisticalMechanics.Stiffness.Retain.Sobolev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The retained set of an ordered phase at zero field for any number of components,
continuity/road.md sections 2 and 3. Every threshold below a positive constant
of the phase may be used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Retain

open Filter MeasureTheory
open Color
open Mark (Axes)
open QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Classical InnerProductSpace ENNReal

variable {N : ℕ+} {β t c : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}

private theorem three_mul (K : ℝ≥0∞) (x : ℝ) :
    3 * K * ENNReal.ofReal x = K * ENNReal.ofReal (3 * x) := by
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  ring

/-- The obstacle set is a random set. -/
theorem random_obstacle (hβ : 0 ≤ β) (E : Axes N) (t : ℝ) :
    IsRandom fun η : SpinConfiguration N => obstacle β E t η η := by
  refine IsRandom.near (D := fun η => low β E t η η) (fun x => ?_) 2
  exact (measurableSet_lt (measurable_height hβ 0
    (⟨E.p, mem_sphere_zero_iff_norm.mpr E.norm_p⟩ : Spin N) x) measurable_const).union
    (measurableSet_lt (measurable_height hβ 0
      (⟨E.q, mem_sphere_zero_iff_norm.mpr E.norm_q⟩ : Spin N) x) measurable_const)

theorem stationary_obstacle (hβ : 0 ≤ β) (E : Axes N) (t : ℝ) : IsStationary β E t where
  measurable_kept := (random_obstacle hβ E t).retained
  measurable_agent := (random_obstacle hβ E t).agent
  measurable_weight := (random_obstacle hβ E t).weight
  kept_shift c η x := by
    rw [kept, obstacle_shift hβ, seen_retained]
    rfl
  agent_shift c η x := by rw [obstacle_shift hβ, seen_agent]
  weight_shift c η e := by rw [obstacle_shift hβ, seen_weight]

theorem high_obstacle (β : ℝ) (E : Axes N) (t : ℝ) : IsHigh β E t := by
  intro η x hx y hy
  have h := retained_near hx hy
  simp only [low, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at h
  exact h

section Single

variable (hs : IsSparse (shade E ν).toMeasure (fun η => obstacle β E t η η) (3 * 1) 6 c)
include hs

private theorem near_obstacle (hc : 0 < c) : HasNearAgents β E ν t := by
  obtain ⟨K, hK, h⟩ := exists_near (C := 6) (by norm_num) hc
  refine ⟨3 * K, c/2, half_pos hc, fun x l => ENNReal.toReal_le_of_le_ofReal ?_ ?_⟩
  · exact mul_nonneg (by linarith only [hK]) (Real.exp_pos _).le
  · refine (h hs x l).trans_eq ?_
    rw [three_mul, one_mul, ← mul_assoc]
    rfl

private theorem moment_obstacle (hβ : 0 ≤ β) (hc : 0 < c) : HasWeightMoments β E ν t := by
  intro k
  obtain ⟨K, _, h⟩ := exists_weight_moment (C := 6) (by norm_num) hc k
  refine ⟨3 * K, fun e => (h (random_obstacle hβ E t) hs e).trans_eq ?_⟩
  rw [three_mul, one_mul]

private theorem regular_obstacle (hc : 0 < c) : ∀ᵐ η ∂(shade E ν).toMeasure,
    Tame (obstacle β E t η η) ∧ ∀ x, HasReach (obstacle β E t η η) x := by
  obtain ⟨_, _, h⟩ := exists_reach (C := 6) (by norm_num) hc
  filter_upwards [ae_tame (C := 6) (by norm_num) hc hs.finite hs.short, ae_all_iff.mpr fun x => (h hs x).1]
    with η h1 h2
  exact ⟨h1, h2⟩

private theorem detour_obstacle (hβ : 0 < β) (ht : 0 < t) (hc : 0 < c) : HasDetours β E ν t := by
  refine ⟨(2 * β * t ^ 2)⁻¹, ?_⟩
  filter_upwards [regular_obstacle hs hc] with η h u
  exact detour_energy hβ ht h.1 h.2 u

private theorem sobolev_obstacle (hβ : 0 < β) (ht : 0 < t) (hc : 0 < c) : HasSobolev β E ν t := by
  have hR := random_obstacle hβ.le E t
  let a := ENNReal.ofReal (2 * β * t ^ 2)⁻¹ * ENNReal.ofReal 29403
  have ha : a ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  refine ⟨fun z R η => a * price (shifted (obstacle β E t η η) z) R ^ 2,
    fun z R => ((hR.price z R).pow_const 2).const_mul a, fun k => ?_, ?_⟩
  · obtain ⟨K, hK, h⟩ := exists_price_moment (C := 6) (by norm_num) hc (2 * k)
    refine ⟨a.toReal ^ k * (3 * K), fun z R hR1 => ?_⟩
    simp only [mul_pow, ← pow_mul]
    rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ha), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ha]
    refine mul_le_mul_right ((h hR hs z R hR1).trans_eq ?_) _
    rw [three_mul, one_mul]
  · obtain ⟨K, _, h⟩ := exists_price_moment (C := 6) (by norm_num) hc 1
    have hfin : ∀ᵐ η ∂(shade E ν).toMeasure, ∀ (z : Site) (R : ℕ), 0 < R →
        price (shifted (obstacle β E t η η) z) R ≠ ∞ := by
      refine ae_all_iff.mpr fun z => ae_all_iff.mpr fun R => ?_
      by_cases hR1 : 0 < R
      · have h1 := h hR hs z R hR1
        simp only [pow_one] at h1
        filter_upwards [ae_lt_top (hR.price z R) (ne_top_of_le_ne_top
          (ENNReal.mul_ne_top hs.finite ENNReal.ofReal_ne_top) h1)] with η hη _
        exact hη.ne
      · exact ae_of_all _ fun η hη => absurd hη hR1
    filter_upwards [regular_obstacle hs hc, hfin, ae_near (C := 6) (by norm_num) hc hs]
      with η h1 h2 h3 u hu z R hR1
    refine (sobolev_agent h1.1 hR1 (h2 z R hR1) (h3 z R hR1) hu
      (detour_energy hβ ht h1.1 h1.2 u)).trans_eq ?_
    simp only [a]
    ring

end Single

/-- The retained set, its representatives and the detours around the blocks. -/
theorem exists_retained (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t, 0 < t → t ≤ t₀ → HasRetainedSet β E ν t := by
  obtain ⟨t₀, c, ht₀, hc, h⟩ := exists_sparse hβ hν ha
  refine ⟨t₀, ht₀, fun t ht htt => ?_⟩
  have hs : IsSparse (shade E ν).toMeasure (fun η => obstacle β E t η η) (3 * 1) 6 c :=
    h t ht htt (shade E ν).toMeasure id id 1 measurable_id measurable_id ENNReal.one_ne_top
      (by rw [Measure.map_id, one_smul]) (by rw [Measure.map_id, one_smul])
  refine ⟨ht, stationary_obstacle hβ.le E t, high_obstacle β E t, ?_, near_obstacle hs hc,
    moment_obstacle hs hβ.le hc, detour_obstacle hs hβ ht hc, sobolev_obstacle hs hβ ht hc⟩
  obtain ⟨K₁, _, hb⟩ := exists_block_bound (C := 6) (by norm_num) hc
  refine ⟨3 * K₁, c/2, half_pos hc, fun Q K _ hK h1 h2 => ?_⟩
  have hs' := h t ht htt Q Prod.fst Prod.snd K measurable_fst measurable_snd hK h1 h2
  refine ⟨ae_tame (C := 6) (by norm_num) hc hs'.finite hs'.short, fun x l =>
    (hb hs'.finite hs'.univ_le hs'.short x l).trans_eq ?_⟩
  rw [three_mul, ← mul_assoc]
  rfl

/-- road.md (6) for both colours. -/
theorem isRare (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) :
    IsRare β E ν E.p ∧ IsRare β E ν E.q :=
  ⟨phase_isRare (u := ⟨E.p, mem_sphere_zero_iff_norm.mpr E.norm_p⟩) hβ hν ha.positive
    (amplitude_p_cover E), phase_isRare (u := ⟨E.q, mem_sphere_zero_iff_norm.mpr E.norm_q⟩) hβ hν
      (ha.equal ▸ ha.positive) (amplitude_q_cover E)⟩

/-- Both heights have a power tail at zero. -/
theorem hasPowerTail (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) :
    HasPowerTail β E ν E.p ∧ HasPowerTail β E ν E.q :=
  ⟨phase_power (u := ⟨E.p, mem_sphere_zero_iff_norm.mpr E.norm_p⟩) hβ hν ha.positive
    (amplitude_p_cover E), phase_power (u := ⟨E.q, mem_sphere_zero_iff_norm.mpr E.norm_q⟩) hβ hν
      (ha.equal ▸ ha.positive) (amplitude_q_cover E)⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Retain
end
