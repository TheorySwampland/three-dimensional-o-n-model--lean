module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Mirror.Approx.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Mirror.Approx.Stability

import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.Spin
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Extend a signed bound for two continuous local readings to
the mirrored conditional covariance of any bounded measurable reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank.Mirror

open Filter Finset MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open Recovery.Cell (information information_le)
open Recovery.Relay.Label (spin_information_union)
open Stiffness.Markov (level mirror mirror_apply mirror_level mirror_preserving reindex)
open scoped Topology

local notation "Ω" => SpinConfiguration 2
local notation "ambient" => (MeasurableSpace.pi : MeasurableSpace Ω)

theorem reflected_box {Q : Finset Site} {r : ℕ} {d : ℤ}
    (hQ : Q ⊆ box r) (hQd : ∀ x ∈ Q, x 0 ≤ -d) :
    Q.image (mirror 0 0) ⊆ box r ∧ ∀ x ∈ Q.image (mirror 0 0), d ≤ x 0 := by
  constructor
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have hy' := (Pressure.box_mem_iff _ _).mp (hQ hy)
    refine (Pressure.box_mem_iff _ _).mpr fun j => ?_
    by_cases hj : j = 0
    · subst j
      rw [mirror_apply]
      have := hy' 0
      omega
    · have he : mirror 0 0 y j = y j := Function.update_of_ne hj _ _
      rw [he]
      exact hy' j
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have := hQd y hy
    rw [mirror_apply]
    omega

private theorem reflect_support {J Q : Finset Site} {F : Ω → ℝ}
    (hJ : (J : Set Site) ⊆ level 0 0) (hF : DependsOn F (↑(Q ∪ J) : Set Site)) :
    DependsOn (reflect F) (↑(J ∪ Q.image (mirror 0 0)) : Set Site) := by
  intro σ τ he
  refine hF fun x hx => he _ ?_
  change mirror 0 0 x ∈ J ∪ Q.image (mirror 0 0)
  rcases mem_union.mp hx with hx | hx
  · exact mem_union_right _ (mem_image_of_mem _ hx)
  · exact mem_union_left _ (by rwa [mirror_level (hJ hx)])

private theorem covariance_integral {W : Type*} {m : MeasurableSpace W} (μ : Measure W)
    [IsProbabilityMeasure μ] (Z : MeasurableSpace W) (hZ : Z ≤ m)
    {F G : W → ℝ} (hb : ∀ ω, |F ω| ≤ 1) :
    (∫ ω, μ[G * F | Z] ω - μ[G | Z] ω * μ[F | Z] ω ∂μ) =
      (∫ ω, F ω * G ω ∂μ) - ∫ ω, μ[F | Z] ω * μ[G | Z] ω ∂μ := by
  have hb' : ∀ᵐ ω ∂μ, ‖μ[F | Z] ω‖ ≤ 1 := by
    simpa only [Real.norm_eq_abs] using
      (ae_bdd_abs_condExp_of_ae_bdd_abs (μ := μ) (m := Z) (.of_forall hb))
  have hi : Integrable (fun ω => μ[G | Z] ω * μ[F | Z] ω) μ :=
    (integrable_condExp (μ := μ) (m := Z) (f := G)).mul_bdd
      (integrable_condExp (μ := μ) (m := Z) (f := F)).aestronglyMeasurable hb'
  calc
    _ = (∫ ω, μ[G * F | Z] ω ∂μ) - ∫ ω, μ[G | Z] ω * μ[F | Z] ω ∂μ :=
      integral_sub integrable_condExp hi
    _ = _ := by
      rw [integral_condExp hZ]
      exact congrArg₂ (· - ·) (integral_congr_ae (.of_forall fun ω => mul_comm (G ω) (F ω)))
        (integral_congr_ae (.of_forall fun ω => mul_comm (μ[G | Z] ω) (μ[F | Z] ω)))

variable {ν : ProbabilityMeasure Ω} {J Q : Finset Site} {D : ℝ}

theorem measurable_covariance (hν : IsFreeBoundaryState betaChi ν)
    (hJ : (J : Set Site) ⊆ level 0 0)
    (h : ∀ f g : Ω → ℝ, Continuous f → Continuous g →
      DependsOn f (↑(J ∪ Q.image (mirror 0 0)) : Set Site) → DependsOn g (↑(J ∪ Q) : Set Site) →
      (∀ ω, |f ω| ≤ 1) → (∀ ω, |g ω| ≤ 1) →
      (∫ ω, f ω*g ω ∂ν.toMeasure) -
        (∫ ω, ν.toMeasure[f | information (J : Set Site)] ω *
          ν.toMeasure[g | information (J : Set Site)] ω ∂ν.toMeasure) ≤ D) :
    ∀ G : Ω → ℝ, Measurable[information (Q : Set Site) ⊔ information (J : Set Site)] G →
      (∀ ω, |G ω| ≤ 1) →
      (∫ ω, covariance ν.toMeasure (information (J : Set Site)) G ω ∂ν.toMeasure) ≤ D := by
  intro G hG hb
  let μ := ν.toMeasure
  have hGJ : Measurable[information (↑(Q ∪ J) : Set Site)] G := by
    rw [Finset.coe_union,← spin_information_union]
    exact hG
  obtain ⟨A,hA,hdep,hAb,hAn⟩ := local_approximation ν hGJ hb
  have hGm : Measurable[ambient] G := hGJ.mono (information_le _) le_rfl
  have hRc (n : ℕ) : Continuous (reflect (A n)) :=
    (hA n).comp (reindex (N := 2) (mirror 0 0)).continuous
  have hRm : Measurable[ambient] (reflect G) :=
    hGm.comp (reindex (N := 2) (mirror 0 0)).continuous.measurable
  have hpres := mirror_preserving betaChi_pos (Recovery.Plane.phase hν) 0 0
  have hRn : Tendsto (fun n => ∫ ω, |reflect (A n) ω-reflect G ω| ∂μ) atTop (𝓝 0) := by
    apply hAn.congr
    intro n
    let F (ω : Ω) := |A n ω-G ω|
    have hFm : Measurable[ambient] F := continuous_abs.measurable.comp ((hA n).measurable.sub hGm)
    have hm : (∫ ω, F (reindex (mirror 0 0) ω) ∂μ) = ∫ ω, F ω ∂μ := by
      rw [← integral_map hpres.measurable.aemeasurable hFm.aestronglyMeasurable,hpres.map_eq]
    exact hm.symm
  have hRba (n : ℕ) : ∀ᵐ ω ∂μ, |reflect (A n) ω| ≤ 1 := .of_forall fun _ => hAb n _
  have hRbg : ∀ᵐ ω ∂μ, |reflect G ω| ≤ 1 := .of_forall fun _ => hb _
  have h₁ := pairing_limit (fun n => (hRc n).aestronglyMeasurable) (fun n => (hA n).aestronglyMeasurable)
    hRm.aestronglyMeasurable hGm.aestronglyMeasurable hRba (fun n => .of_forall (hAb n))
    hRbg (.of_forall hb) hRn hAn
  have h₂ := conditional_pairing_limit (information (J : Set Site)) (fun n => (hRc n).aestronglyMeasurable)
    (fun n => (hA n).aestronglyMeasurable) hRm.aestronglyMeasurable hGm.aestronglyMeasurable
    hRba (fun n => .of_forall (hAb n)) hRbg (.of_forall hb) hRn hAn
  change (∫ ω, μ[G * reflect G | information (J : Set Site)] ω -
    μ[G | information (J : Set Site)] ω * μ[reflect G | information (J : Set Site)] ω ∂μ) ≤ D
  rw [covariance_integral (F := reflect G) (G := G) μ (information (J : Set Site)) (information_le _)
    (fun ω => hb (reindex (mirror 0 0) ω))]
  refine le_of_tendsto (h₁.sub h₂) (.of_forall fun n => ?_)
  exact h (reflect (A n)) (A n) (hRc n) (hA n) (reflect_support hJ (hdep n))
    (by simpa only [union_comm] using hdep n) (fun ω => hAb n _) (hAb n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank.Mirror
end
