module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Erase.Product

import ONModel3D.StatisticalMechanics.GibbsLimit
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! Conditioning on a subwindow keeps its observed spins fixed.
The other spins are integrated against the window density and
the independent reference law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank

open Finset MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Recovery.Cell (information information_eq information_le measurable_local)
open StatisticalMechanics.LayerBridge.Exterior (read)
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {X Q : Finset Site} {f : Ω → ℝ}

private theorem window_integral (hν : IsFreeBoundaryState betaChi ν) (A : Finset Site)
    (hF : Measurable f) (hdep : DependsOn f (A : Set Site)) (σ : Ω) :
    (∫ ω, f ω ∂ν.toMeasure) = erase A (fun ω => f ω*density ν A ω) σ := by
  let F (η : Pattern 2 A) := f (fillRegion A σ η)
  have hF' : Measurable F := hF.comp (continuous_fill A σ).measurable
  have he := integral_window (resamplesWindow_of_gibbs (free_isGibbs hν) A) hF'
  calc
    _ = ∫ ω, F (read A ω) ∂ν.toMeasure := by
      apply integral_congr_ae
      refine .of_forall fun ω => hdep fun i hi => ?_
      simp only [fillRegion,dite_eq_left (show i ∈ A from hi),LayerBridge.Exterior.read]
    _ = ∫ η, F η * windowDensity 2 A (betaChi,ν) η ∂reference 2 A := he
    _ = _ := by
      apply integral_congr_ae
      refine .of_forall fun η => congrArg (F η * ·) (congrArg (windowDensity 2 A (betaChi,ν)) ?_)
      funext i
      simp only [LayerBridge.Exterior.read,fillRegion,dite_eq_left i.prop]

private theorem window_integral_split (hν : IsFreeBoundaryState betaChi ν) (hX : X ⊆ Q)
    (hf : Bounded f) (hu : DependsOn f (Q : Set Site)) (σ : Ω) :
    (∫ ω, f ω ∂ν.toMeasure) =
      erase X (erase (Q \ X) (fun ω => f ω*density ν Q ω)) σ := by
  let w (ω : Ω) := f ω*density ν Q ω
  have hw : Bounded w := hf.mul (density_bounded ν Q)
  calc
    _ = erase Q w σ := window_integral hν Q hf.meas hu σ
    _ = erase (X ∪ (Q \ X)) w σ := congrArg (fun A => erase A w σ) (union_sdiff_of_subset hX).symm
    _ = _ := erase_union (disjoint_sdiff (s := X) (t := Q)) hw σ

theorem erase_condExp (hν : IsFreeBoundaryState betaChi ν) (hX : X ⊆ Q)
    (hf : Bounded f) (hu : DependsOn f (Q : Set Site)) :
    ν.toMeasure[f | information (X : Set Site)] =ᵐ[ν.toMeasure] fun σ =>
      erase (Q \ X) (fun ω => f ω*density ν Q ω) σ / density ν X σ := by
  let w (ω : Ω) := f ω*density ν Q ω
  let a := erase (Q \ X) w
  let g (ω : Ω) := a ω / density ν X ω
  have hAb : Bounded a := erase_bounded _ (hf.mul (density_bounded ν Q))
  have hA : DependsOn a (X : Set Site) := by
    refine (erase_depends (Q \ X) (fun _ _ he => congrArg₂ (· * ·) (hu he)
      (density_depends ν Q he))).mono ?_
    intro x hx
    obtain ⟨hxQ,hxN⟩ := mem_sdiff.mp hx
    by_contra hxX
    exact hxN (mem_sdiff.mpr ⟨hxQ,hxX⟩)
  have hGb : Bounded g := by
    let W : C(Pattern 2 X, ℝ) := ⟨fun η => 1/windowDensity 2 X (betaChi,ν) η,
      continuous_const.div (windowDensity 2 X (betaChi,ν)).continuous
        (fun η => (windowDensity_pos betaChi ν η).ne')⟩
    have hi : Bounded (fun ω => 1/density ν X ω) :=
      ⟨measurable_const.div (density_cont ν X).measurable, ‖W‖,fun ω => by
        rw [← Real.norm_eq_abs]
        change ‖W (read X ω)‖ ≤ ‖W‖
        exact W.norm_coe_le_norm (read X ω)⟩
    simpa only [g,div_eq_mul_inv,one_mul] using hAb.mul hi
  have hG : Measurable[information (X : Set Site)] g :=
    (measurable_local hAb.meas hA).div
      (measurable_local (density_cont ν X).measurable (density_depends ν X))
  refine (ae_eq_condExp_of_forall_setIntegral_eq (information_le _) (hf.integrable ν.toMeasure)
    (fun _ _ _ => (hGb.integrable ν.toMeasure).integrableOn) ?_
    hG.stronglyMeasurable.aestronglyMeasurable).symm
  intro S hS _
  have hSX := hS
  rw [information_eq] at hSX
  have hS0 : MeasurableSet S := (information_le (X : Set Site)) S hS
  let fS := S.indicator f
  let gS := S.indicator g
  have hfS : Bounded fS := hf.indicator hS0
  have hgS : Measurable[information (X : Set Site)] gS := hG.indicator hS
  have hgSd : DependsOn gS (X : Set Site) := by
    apply CenterPlane.dependsOn_of_observed
    rwa [← information_eq]
  have hfSd : DependsOn fS (Q : Set Site) := by
    intro σ τ he
    have hm := hSX.2 σ τ (fun i hi => he i (hX hi))
    by_cases hσ : σ ∈ S
    · simp only [fS,Set.indicator_of_mem hσ,Set.indicator_of_mem (hm.mp hσ),hu he]
    · simp only [fS,Set.indicator_of_notMem hσ,Set.indicator_of_notMem (fun hτ => hσ (hm.mpr hτ))]
  have hfill (ω : Ω) (η : Pattern 2 (Q \ X)) : fillRegion (Q \ X) ω η ∈ S ↔ ω ∈ S := by
    refine hSX.2 _ _ fun i hi => ?_
    have hnio : i ∉ Q \ X := fun hi' => (mem_sdiff.mp hi').2 hi
    simp only [fillRegion,dite_eq_right hnio]
  have hInd (ω : Ω) :
      erase (Q \ X) (fun τ => fS τ*density ν Q τ) ω = S.indicator a ω := by
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω]
      apply integral_congr_ae
      exact .of_forall fun η =>
        congrArg (fun u => u*density ν Q (fillRegion (Q \ X) ω η))
          (Set.indicator_of_mem ((hfill ω η).mpr hω) f)
    · rw [Set.indicator_of_notMem hω]
      unfold erase
      rw [← integral_zero (μ := reference 2 (Q \ X)) (G := ℝ)]
      apply integral_congr_ae
      exact .of_forall fun η => by
        simp only [fS,Set.indicator_of_notMem (fun h => hω ((hfill ω η).mp h)),zero_mul]
  have hGind (ω : Ω) : gS ω*density ν X ω = S.indicator a ω := by
    by_cases hω : ω ∈ S
    · simp only [gS,Set.indicator_of_mem hω,g,div_mul_cancel₀ _ (density_pos ν X ω).ne']
    · simp only [gS,Set.indicator_of_notMem hω,zero_mul]
  obtain ⟨σ⟩ := nonempty_of_isProbabilityMeasure ν.toMeasure
  rw [← integral_indicator hS0,← integral_indicator hS0]
  exact (window_integral hν X (hgS.mono (information_le _) le_rfl) hgSd σ).trans
    ((integral_congr_ae (.of_forall fun η => (hGind _).trans (hInd _).symm)).trans
      (window_integral_split hν hX hfS hfSd σ).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank
end
