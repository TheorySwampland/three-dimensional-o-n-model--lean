module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Harmonic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Row
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Free
import ONModel3D.StatisticalMechanics.PhaseDiagram.Influence
import ONModel3D.StatisticalMechanics.ExternalField.Kernel.Cancel

/-! Two separate windows can be resampled in succession under a Gibbs
law. The relay signal is unchanged by an update outside its neighborhood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Exterior
open Equator.Window.Ramp.Budget.Trial

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {A D T : Finset Site}
    {G F : SpinConfiguration 2 → ℝ}

private theorem neighborhood_mono (h : A ⊆ D) : neighborhood A ⊆ neighborhood D := by
  unfold neighborhood
  exact Finset.union_subset_union h (Finset.union_subset_union
    (Finset.image_mono Prod.fst (incident_mono h)) (Finset.image_mono target (incident_mono h)))

private theorem update_depends (hF : Continuous F)
    (hdep : DependsOn F (neighborhood D : Set Site)) :
    DependsOn (fun σ => ∫ τ, F τ ∂(updateLaw β D σ).toMeasure) (neighborhood D : Set Site) := by
  intro σ τ he
  let f : C(SpinConfiguration 2,ℝ) := ⟨F,hF⟩
  have hfill (η : Pattern 2 D) : f (fillRegion D σ η) = f (fillRegion D τ η) := by
    apply hdep
    intro x hx
    by_cases h : x ∈ D
    · simp [fillRegion,h]
    · simp [fillRegion,h,he x hx]
  change (∫ z, f z ∂(updateLaw β D σ).toMeasure) = ∫ z, f z ∂(updateLaw β D τ).toMeasure
  simp only [integral_updateLaw,resample,finiteExpectation,hfill,weight_eq_of_neighborhood he]

private theorem fill_fixed {U : Finset Site} (hF : DependsOn F (U : Set Site))
    (hUT : Disjoint U T) (σ : SpinConfiguration 2) (η : Pattern 2 T) :
    F (fillRegion T σ η) = F σ := by
  apply hF
  intro x hx
  rw [fillRegion, dite_eq_right (Finset.disjoint_left.mp hUT hx)]

private theorem integral_update_mul (hν : IsGibbsState β ν) (T : Finset Site)
    (hF : Continuous F) (hG : Continuous G)
    (hfix : ∀ σ η, G (fillRegion T σ η) = G σ) :
    (∫ σ, F σ * G σ ∂ν.toMeasure) =
      ∫ σ, (∫ τ, F τ ∂(updateLaw β T σ).toMeasure) * G σ ∂ν.toMeasure := by
  let f : C(SpinConfiguration 2,ℝ) := ⟨F,hF⟩
  let g : C(SpinConfiguration 2,ℝ) := ⟨G,hG⟩
  have hi : Integrable (fun σ => F σ * G σ) ν.toMeasure :=
    (hF.mul hG).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (integral_update_of_gibbs hν T hi).trans ?_
  apply integral_congr_ae
  refine ae_of_all _ fun σ => ?_
  change (∫ τ, (f*g) τ ∂(updateLaw β T σ).toMeasure) =
    (∫ τ, f τ ∂(updateLaw β T σ).toMeasure) * g σ
  rw [integral_updateLaw,integral_updateLaw,ExternalField.resample_mul_exterior β T f g hfix]

theorem update_product_of_gibbs (hν : IsGibbsState β ν) (hA : A ⊆ D)
    (hsep : Disjoint T (neighborhood D)) (hG : Continuous G) (hF : Continuous F)
    (hGs : DependsOn G (A : Set Site)) (hFs : DependsOn F (T : Set Site)) :
    (∫ σ, G σ * F σ ∂ν.toMeasure) =
      ∫ σ, (∫ τ, G τ ∂(updateLaw β D σ).toMeasure) *
        (∫ τ, F τ ∂(updateLaw β T σ).toMeasure) ∂ν.toMeasure := by
  let M (σ : SpinConfiguration 2) := ∫ τ, G τ ∂(updateLaw β D σ).toMeasure
  have hm : Continuous M := by
    let g : C(SpinConfiguration 2,ℝ) := ⟨G,hG⟩
    change Continuous (fun σ => ∫ τ, g τ ∂(updateLaw β D σ).toMeasure)
    simp only [integral_updateLaw]
    exact continuous_resample β D g
  have hMD : DependsOn M (neighborhood D : Set Site) :=
    update_depends (β := β) hG (hGs.mono (Finset.coe_subset.mpr (hA.trans (subset_neighborhood D))))
  have hTD : Disjoint T D := hsep.mono_right (subset_neighborhood D)
  calc
    _ = ∫ σ, M σ * F σ ∂ν.toMeasure := integral_update_mul hν D hG hF (fill_fixed hFs hTD)
    _ = _ := by
      simpa only [M,mul_comm] using integral_update_mul hν T hF hm (fill_fixed hMD hsep.symm)

theorem update_product (b : Length.Band) (hA : A ⊆ D)
    (hsep : Disjoint T (neighborhood D)) (hG : Continuous G) (hF : Continuous F)
    (hGs : DependsOn G (A : Set Site)) (hFs : DependsOn F (T : Set Site)) :
    (∫ σ, G σ * F σ ∂(XY.freeState b).toMeasure) =
      ∫ σ, (∫ τ, G τ ∂(updateLaw b D σ).toMeasure) *
        (∫ τ, F τ ∂(updateLaw b T σ).toMeasure) ∂(XY.freeState b).toMeasure :=
  update_product_of_gibbs (XY.freeState_gibbs b) hA hsep hG hF hGs hFs

private theorem channel_depends (hA : A ⊆ D) (x : Pattern 2 A) :
    DependsOn (fun σ => Relay.channel β ν D A σ x) (neighborhood D : Set Site) := by
  intro σ τ he
  let f (ω : SpinConfiguration 2) := conditionalDensity β A ω x
  have hf : Continuous f :=
    (continuous_conditionalDensity 2 A).comp ((continuous_const.prodMk continuous_id).prodMk
      continuous_const)
  have hfd : DependsOn f (neighborhood D : Set Site) := by
    intro u v huv
    have hh : ∀ y ∈ neighborhood A, u y = v y := fun y hy => huv y (neighborhood_mono hA hy)
    simp only [f,conditionalDensity,weight_eq_of_neighborhood hh]
  have h : windowDensity 2 A (β,updateLaw β D σ) x = windowDensity 2 A (β,updateLaw β D τ) x := by
    simp only [windowDensity_apply]
    exact update_depends hf hfd he
  simp only [Relay.channel,ratio,h]

theorem signal_depends (hA : A ⊆ D) (i : Fin 2) :
    DependsOn (fun σ => Relay.signal β ν D A σ i) (neighborhood D : Set Site) := by
  intro σ τ he
  have hn :
      (∫ u : Spin 2, u.val i * Relay.channel β ν D A σ (fun _ => u) ∂sphereLaw 2) =
        ∫ u : Spin 2, u.val i * Relay.channel β ν D A τ (fun _ => u) ∂sphereLaw 2 :=
    integral_congr_ae (ae_of_all _ fun u =>
      congrArg (u.val i * ·) (channel_depends hA (fun _ => u) he))
  exact congrArg (fun v => v / (Relay.peak β ν D A * Relay.harmonic β ν D A 1)) hn

theorem update_signal (b : Length.Band) (hA : A ⊆ D)
    (hsep : Disjoint T (neighborhood D)) (hF : Continuous F) (i : Fin 2) :
    (∫ σ, Relay.signal b (XY.freeState b) D A σ i * F σ ∂(XY.freeState b).toMeasure) =
      ∫ σ, Relay.signal b (XY.freeState b) D A σ i *
        (∫ τ, F τ ∂(updateLaw b T σ).toMeasure) ∂(XY.freeState b).toMeasure := by
  simpa only [mul_comm] using integral_update_mul (XY.freeState_gibbs b) T hF
    (Relay.continuous_signal b (XY.freeState b) D A i)
    (fill_fixed (signal_depends (β := (b:ℝ)) (ν := XY.freeState b) hA i) hsep.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact
end
