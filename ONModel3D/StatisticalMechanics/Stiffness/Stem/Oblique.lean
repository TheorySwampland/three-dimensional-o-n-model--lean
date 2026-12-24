module

public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Apart
public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Reversed
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Price
import ONModel3D.StatisticalMechanics.Stiffness.Amplitude.Moment
import ONModel3D.StatisticalMechanics.PhaseDiagram.StrongMixing
import ONModel3D.StatisticalMechanics.PhaseDiagram.ContinuousDiagram
import ONModel3D.StatisticalMechanics.Stiffness.Color.Empty
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! On an axis with a nonzero mean the two-point function has a positive limit,
since the phase is mixing. Hence the free distances cannot grow linearly on
this axis, continuity/stem.md section 1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem

open Filter MeasureTheory ProbabilityTheory PhaseDiagram
open Color (amplitude coordinate)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {p : SpinSpace N}

/-- The free two-point function with the amplitudes on an axis. -/
def paired (β : ℝ) (p : SpinSpace N) (x y : Site) (σ : SpinConfiguration N) : ℝ :=
  amplitude p σ x * amplitude p σ y * free β (amplitude p σ) x y

/-- A unit vector as a spin. -/
def unitSpin (p : SpinSpace N) (hp : ‖p‖ = 1) : Spin N := ⟨p, mem_sphere_zero_iff_norm.mpr hp⟩

theorem paired_mem (hβ : 0 ≤ β) (hp : ‖p‖ = 1) (x y : Site) (σ : SpinConfiguration N) :
    paired β p x y σ ∈ Set.Icc (0:ℝ) 1 := free_pair_mem hβ (unitSpin p hp) σ x y

theorem integrable_paired (hβ : 0 ≤ β) (hp : ‖p‖ = 1) (x y : Site) :
    Integrable (paired β p x y) ν.toMeasure := by
  refine Integrable.of_bound (measurable_free_pair β p x y).aestronglyMeasurable 1
    (ae_of_all _ fun σ => ?_)
  have h := paired_mem hβ hp x y σ
  rw [Real.norm_of_nonneg h.1]
  exact h.2

theorem paired_le_free (hβ : 0 ≤ β) (hp : ‖p‖ = 1) (x y : Site) (σ : SpinConfiguration N) :
    paired β p x y σ ≤ free β (amplitude p σ) x y := by
  have h1 := amplitude_unit hp σ x
  have h2 := amplitude_unit hp σ y
  exact mul_le_of_le_one_left (free_nonneg hβ (fun z => (amplitude_unit hp σ z).1) x y)
    ((mul_le_of_le_one_left h2.1 h1.2).trans h2.2)

theorem continuous_coordinate_pair (p : SpinSpace N) (x y : Site) :
    Continuous fun σ : SpinConfiguration N => coordinate p σ x * coordinate p σ y :=
  (Color.continuous_coordinate_at p x).mul (Color.continuous_coordinate_at p y)

theorem not_apart_oblique (hN : 2 ≤ N.val) (hβ : 0 < β) (hν : IsPhase β ν) (hp : ‖p‖ = 1)
    (h0 : ⟪p, magnetization ν⟫_ℝ ≠ 0) (k : Fin 3) {l ρ : ℝ} (hl : 0 < l)
    (h : ∀ η : ℝ, 0 < η → ∃ᶠ L : ℕ in atTop, ν.toMeasure.real (close β l p k ρ L) ≤ η) : False := by
  have hc : 0 < ⟪p, magnetization ν⟫_ℝ ^ 2 := by positivity
  set c := ⟪p, magnetization ν⟫_ℝ ^ 2 with hcdef
  let X : SpinConfiguration N → ℝ := fun σ => coordinate p σ 0
  have hXc : Continuous X := Color.continuous_coordinate_at p 0
  have hX : MemLp X 2 ν.toMeasure := hXc.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hinj : Function.Injective fun L : ℕ => (Pi.single k (L : ℤ) : Site) := fun a b hab => by
    exact_mod_cast Pi.single_injective k hab
  have hpure := ergodic_pure_of_two_le hN hβ (Amplitude.ergodic_of_phase hβ hν)
  have h1 := (tendsto_covariance_of_pure hν.stationary hpure hν.gibbs hX hX).comp
    hinj.tendsto_cofinite
  rw [Nat.cofinite_eq_atTop] at h1
  have h2 (L : ℕ) : cov[X, X ∘ shift (Pi.single k (L : ℤ)); ν.toMeasure] =
      ∫ σ, coordinate p σ 0 * coordinate p σ (Pi.single k (L : ℤ)) ∂ν.toMeasure - c := by
    have hY : MemLp (X ∘ shift (Pi.single k (L : ℤ))) 2 ν.toMeasure :=
      (hXc.comp (continuous_shift _)).memLp_of_hasCompactSupport (.of_compactSpace _)
    have h3 (σ : SpinConfiguration N) : (X ∘ shift (Pi.single k (L : ℤ))) σ =
        coordinate p σ (Pi.single k (L : ℤ)) := by
      change ⟪p, (σ (_ + 0)).val⟫_ℝ = ⟪p, (σ _).val⟫_ℝ
      rw [add_zero]
    rw [covariance_eq_sub hX hY]
    simp only [Pi.mul_apply, h3, X, Color.integral_coordinate hν.stationary]
    rw [hcdef, sq]
  have h3 : ∀ᶠ L : ℕ in atTop, c / 2 <
      ∫ σ, coordinate p σ 0 * coordinate p σ (Pi.single k (L : ℤ)) ∂ν.toMeasure := by
    filter_upwards [h1.eventually_const_lt (show -(c / 2) < 0 by linarith only [hc])] with L hL
    simp only [Function.comp_apply] at hL
    rw [h2 L] at hL
    linarith only [hL]
  have h4 : Tendsto (fun L : ℕ => Real.exp (-(l * L / 4))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
    exact (tendsto_natCast_atTop_atTop.const_mul_atTop hl).atTop_div_const (by norm_num)
  obtain ⟨L, hL, h5, h6⟩ := ((h (c / 4) (by positivity)).and_eventually
    (h3.and (h4.eventually_lt_const (show 0 < c / 4 by positivity)))).exists
  have h7 : ∫ σ, coordinate p σ 0 * coordinate p σ (Pi.single k (L : ℤ)) ∂ν.toMeasure ≤
      ∫ σ, paired β p 0 (Pi.single k (L : ℤ)) σ ∂ν.toMeasure :=
    integral_pair_le_free hN hβ hν.stationary hν.gibbs (unitSpin p hp) 0 _
  have hm := measurableSet_close β l p k ρ L
  have h8 : ∫ σ, paired β p 0 (Pi.single k (L : ℤ)) σ ∂ν.toMeasure ≤
      ∫ σ, (Real.exp (-(l * L / 4)) + (close β l p k ρ L).indicator (fun _ => (1:ℝ)) σ) ∂ν.toMeasure := by
    refine integral_mono_ae (integrable_paired hβ.le hp _ _)
      ((integrable_const _).add ((integrable_const 1).indicator hm)) ?_
    filter_upwards [ae_inner hβ.le hν.gibbs hp] with σ hσ
    have h0r : (0 : Site) ∈ box ⌊ρ * L⌋₊ := by simp [box]
    by_cases hs : σ ∈ close β l p k ρ L
    · rw [Set.indicator_of_mem hs]
      exact (paired_mem hβ.le hp _ _ σ).2.trans (le_add_of_nonneg_left (Real.exp_pos _).le)
    · rw [Set.indicator_of_notMem hs, add_zero]
      have h9 := free_le_of_not_close hβ hσ hs h0r h0r
      rw [add_zero] at h9
      exact (paired_le_free hβ.le hp _ _ σ).trans h9
  rw [integral_add (integrable_const _) ((integrable_const 1).indicator hm),
    integral_const, probReal_univ, one_smul, integral_indicator_const _ hm, smul_eq_mul, mul_one] at h8
  linarith only [h5, h6, h7, h8, hL, hc]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem
end
