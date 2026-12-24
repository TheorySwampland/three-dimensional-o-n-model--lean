module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Balance
public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Below
public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Estimate
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.LatticeSide
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Residual

/-! Plane predictions of readings on the lower side. A joint field with a test on the left
side reads the closed lower side. Pairings of two predictions are pairings with the
mirror image, continuity/orbit-score.md, section 2, before (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open Filter MeasureTheory QFTInfra.Foundation
open Joint (Compact Test compFlip div dot cur spin jointField spinField covariance HasSystems
  HasSpinPair)
open Markov (level lower mirror reindex given)
open CenterPlane (observed observed_le)
open QuantumFieldTheory.SpinField.OrderedPhase (Scale newtonPair newtonPair_symm)
open QuantumFieldTheory.SpinField.OrderedPhase.Wick (Normal)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped Topology

variable {N : ℕ+} {β κ c m a : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N} {z y : SpinSpace N}

/-- The mean given the spins of the plane `x 0 = 0`, at every configuration. -/
abbrev plain (ν : ProbabilityMeasure (SpinConfiguration N)) (F : SpinConfiguration N → ℝ) :
    SpinConfiguration N → ℝ := cond (observed N (level 0 0)) ν.toMeasure F

theorem mirror_site : ⇑(mirror 0 0) = (Normal.axis 0).mirror.site := funext mirror_zero

theorem joint_reindex (hT : T.adjoint = -T) (r : Scale) (v : Test) (σ : SpinConfiguration N) :
    jointField β T z y r v (reindex (mirror 0 0) σ) = jointField β T z y r (Joint.flip (.axis 0) v) σ := by
  rw [← Joint.jointField_mirror hT]
  refine congrArg _ ?_
  change σ ∘ ⇑(mirror 0 0) = _
  rw [mirror_site]

/-- A test on the left side reads the closed lower side. -/
theorem dependsOn_joint_lower (hT : T.adjoint = -T) (r : Scale) {v : Test} {d : ℝ} (hd : d < 0)
    (hv : ∀ i, IsBelow d (v i)) : DependsOn (jointField (N := N) β T z y r v) (lower 0 0) := by
  let w := Joint.flip (.axis 0) v
  have h0 : ∀ i (p : Point 2), (Normal.axis 0).level p ≤ 0 → w i p = 0 := by
    intro i p hp
    have h1 : d < back p 0 := by
      rw [back_zero]
      exact hd.trans_le (neg_nonneg.mpr hp)
    cases i with
    | none => exact hv none _ h1
    | some i =>
      rw [Joint.flip_some_apply]
      exact Finset.sum_eq_zero fun j _ => by
        rw [show v (some j) ((Normal.axis 0).mirror.reflect p) = 0 from hv (some j) _ h1, mul_zero]
  have h2 (σ : SpinConfiguration N) :
      jointField β T z y r v σ = jointField β T z y r w (reindex (mirror 0 0) σ) := by
    rw [joint_reindex hT, Joint.flip_flip]
  intro σ τ h
  rw [h2, h2]
  refine Joint.dependsOn_joint z y r w fun x hx => h _ ?_
  have h3 : 0 ≤ x 0 := Joint.siteSupport_subset (.axis 0) r h0 hx
  change mirror 0 0 x 0 ≤ 0
  rw [mirror_coordinate]
  omega

section Pairing

variable (hβ : 0 < β) (hν : IsPhase β ν) {F G : SpinConfiguration N → ℝ} (hF : Continuous F)
  (hG : Continuous G) (hFl : DependsOn F (lower 0 0)) (hGl : DependsOn G (lower 0 0))
include hβ hν hF hG hFl hGl

theorem integral_plain_mul :
    ∫ σ, plain ν F σ * plain ν G σ ∂ν.toMeasure =
      ∫ σ, F (reindex (mirror 0 0) σ) * G σ ∂ν.toMeasure := by
  have h2 {H : SpinConfiguration N → ℝ} (hH : Continuous H) : MemLp H 2 ν.toMeasure :=
    hH.memLp_of_hasCompactSupport (.of_compactSpace _)
  rw [Markov.integral_mirror_mul hβ hν (h2 hF)
    (Markov.stronglyMeasurable_of_dependsOn (T := ⟨F, hF⟩) hFl) (h2 hG)
    (Markov.stronglyMeasurable_of_dependsOn (T := ⟨G, hG⟩) hGl)]
  refine integral_congr_ae ?_
  filter_upwards [cond_given (ν := ν) (level 0 0) hF, cond_given (ν := ν) (level 0 0) hG] with σ h3 h4
  change cond _ _ F σ * cond _ _ G σ = _
  rw [h3, h4]

/-- A prediction pairs with a reading of the upper side like the reading itself. -/
theorem integral_plain_reindex :
    ∫ σ, plain ν F σ * G (reindex (mirror 0 0) σ) ∂ν.toMeasure =
      ∫ σ, F σ * G (reindex (mirror 0 0) σ) ∂ν.toMeasure := by
  have hGθ : Continuous fun σ => G (reindex (mirror 0 0) σ) := hG.comp (reindex (mirror 0 0)).continuous
  have hFb : ∃ c, ∀ σ, |plain ν F σ| ≤ c := (exists_bound hF).imp fun c h => abs_cond_le h.2
  rw [← integral_mul_cond (observed_le N _) (measurable_cond hF) hFb hGθ]
  have h1 : ∫ σ, F σ * G (reindex (mirror 0 0) σ) ∂ν.toMeasure =
      ∫ σ, plain ν F σ * plain ν G σ ∂ν.toMeasure := by
    rw [show (∫ σ, plain ν F σ * plain ν G σ ∂ν.toMeasure) =
      ∫ σ, plain ν G σ * plain ν F σ ∂ν.toMeasure from
        integral_congr_ae (.of_forall fun σ => mul_comm _ _), integral_plain_mul hβ hν hG hF hGl hFl]
    exact integral_congr_ae (.of_forall fun σ => mul_comm _ _)
  rw [h1]
  refine integral_congr_ae ?_
  filter_upwards [cond_given (ν := ν) (level 0 0) hG, cond_given (ν := ν) (level 0 0) hGθ,
    Markov.given_mirror hβ hν (i := 0) (c := 0) (Turn.integrable_continuous hG)] with σ h2 h3 h4
  change plain ν F σ * cond _ _ _ σ = _
  rw [h3, h4, ← h2]

end Pairing

theorem plain_sq_le {F : SpinConfiguration N → ℝ} (hF : Continuous F) :
    ∫ σ, plain ν F σ ^ 2 ∂ν.toMeasure ≤ ∫ σ, F σ ^ 2 ∂ν.toMeasure := by
  rw [← integral_cond (G := fun σ => F σ ^ 2) (observed_le N (level 0 0)) (hF.pow 2)]
  refine integral_mono (?_ : Integrable _ _) (integrable_cond (observed_le N _) (hF.pow 2)) fun σ => ?_
  · obtain ⟨c, h0, hc⟩ := exists_bound hF
    exact integrable_bounded (c := c ^ 2) (((measurable_cond hF).mono (observed_le N _) le_rfl).pow_const 2)
      fun σ => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_cond_le hc σ) 2
  · exact IsRegular.integral_pow_le even_two (Turn.integrable_continuous hF)
      (Turn.integrable_continuous (hF.pow 2))

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
