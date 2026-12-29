module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Deficit.Basic
import Mathlib.Tactic.Linarith

/-! Tower inequality for the normalized aligned-window deficit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Deficit

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Surface
open Equator.Window.Ramp.Budget.Trial.Relay
open Equator.Window.Ramp.Budget.Trial.Relay.Angle
local notation "Ω" => SpinConfiguration 2

variable {β : ℝ} {D S C : Finset Site} {μ : ProbabilityMeasure Ω}

theorem update (hβ : 0 ≤ β) (h : S ⊆ D) (σ : Ω) :
    (∫ τ, score β S C τ ∂(updateLaw β D σ).toMeasure) = score β D C σ := by
  have hi := Invariant.full (XY.freeState_free hβ) C
  simp only [score_eq β (XY.freeState β),integral_mul_const,Collar.ground_tower hi h]

theorem top_le (hβ : 0 ≤ β) (h : S ⊆ D) : top β D C ≤ top β S C := by
  let σ := (exists_max β D C).choose
  change score β D C σ ≤ _
  rw [← update hβ h]
  refine (integral_mono ((continuous_score β S C).integrable_of_hasCompactSupport
    (.of_compactSpace _)) (integrable_const (top β S C)) (le_top β S C)).trans_eq ?_
  rw [integral_const,probReal_univ,one_smul]

theorem compare (hβ : 0 ≤ β) (h : S ⊆ D) (σ : Ω) :
    loss β D C σ ≤ ∫ τ, loss β S C τ ∂(updateLaw β D σ).toMeasure := by
  have hi := (continuous_score β S C).integrable_of_hasCompactSupport
    (μ := (updateLaw β D σ).toMeasure) (.of_compactSpace _)
  simp only [loss]
  rw [integral_sub (integrable_const _) (hi.div_const _),integral_const,probReal_univ,
    one_smul,integral_div,update hβ h]
  exact sub_le_sub_left
    (div_le_div_of_nonneg_left (score_pos _ _ _ _).le (top_pos _ _ _) (top_le hβ h)) _

theorem attained (hβ : 0 ≤ β) (hi : Invariant β μ C) (hu : ResamplesWindow β C μ)
    (h : C ⊆ D) (ht : 0 < harmonic β μ D C 1) :
    top β D C = score β D C XY.aligned := by
  refine le_antisymm ?_ (le_top ..)
  unfold top
  rw [score_eq β μ,score_eq β μ D C XY.aligned]
  refine mul_le_mul_of_nonneg_right ?_ (windowDensity_pos _ _ _).le
  exact (div_le_one (peak_pos _ _ _ _)).mp (fraction_le_one hβ hi hu h ht _)

theorem loss_eq (hβ : 0 ≤ β) (hi : Invariant β μ C) (hu : ResamplesWindow β C μ)
    (h : C ⊆ D) (ht : 0 < harmonic β μ D C 1) (σ : Ω) :
    loss β D C σ = 1 - fraction β μ D C σ := by
  rw [loss,attained hβ hi hu h ht,score_eq β μ,score_eq β μ D C XY.aligned]
  unfold fraction peak
  rw [mul_div_mul_right _ _ (windowDensity_pos _ _ _).ne']

theorem mean (hβ : 0 ≤ β) (hi : Invariant β μ C) (hu : InRegion β D μ)
    (h : C ⊆ D) (ht : 0 < harmonic β μ D C 1)
    (hp : peak β μ D C ≤ 1 + 8 * harmonic β μ D C 2) :
    (∫ σ, loss β D C σ ∂μ.toMeasure) ≤ 8 * harmonic β μ D C 2 := by
  have hr := peak_pos β μ D C
  have hv := ((continuous_fraction β μ D C).integrable_of_hasCompactSupport
    (μ := μ.toMeasure) (.of_compactSpace _))
  simp only [loss_eq hβ hi (hu C h).window h ht]
  rw [integral_sub (integrable_const _) hv,integral_const,probReal_univ,one_smul,
    hi.fraction_average (hu D le_rfl)]
  have he : 1 - 1 / peak β μ D C = (peak β μ D C - 1) / peak β μ D C := by
    rw [sub_div,div_self hr.ne']
  rw [he,div_le_iff₀ hr]
  exact (sub_le_iff_le_add'.mpr hp).trans (le_mul_of_one_le_right
    (mul_nonneg (by norm_num) (harmonic_nonneg hβ μ h 2)) (one_le_peak hβ hi hu h ht))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Deficit
