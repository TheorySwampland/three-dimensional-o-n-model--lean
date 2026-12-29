module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.PiSystem

/-! Products of regional events suffice to identify conditional
expectations on the joint magnetic record. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint.Pi

open MeasureTheory MeasurableSpace

variable {Ξ I : Type*} {A : I → MeasurableSpace Ξ} [m : MeasurableSpace Ξ]
    {μ : Measure Ξ} {f g : Ξ → ℝ}

theorem events (ha : ∀ i, A i ≤ m) (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ U : I → Set Ξ, (∀ i, MeasurableSet[A i] (U i)) →
      (∫ x in ⋂ i, U i, f x ∂μ) = ∫ x in ⋂ i, U i, g x ∂μ)
    (s : Set Ξ) (hs : MeasurableSet[⨆ i, A i] s) :
    (∫ x in s, f x ∂μ) = ∫ x in s, g x ∂μ := by
  let C := piiUnionInter (fun i => {t | MeasurableSet[A i] t}) Set.univ
  have hc : (⨆ i, A i) = generateFrom C := by
    simpa only [Set.mem_univ,iSup_pos] using (generateFrom_piiUnionInter_measurableSet A Set.univ).symm
  have hp : IsPiSystem C :=
    isPiSystem_piiUnionInter _ (fun i => @isPiSystem_measurableSet Ξ (A i)) _
  have hm := iSup_le ha
  have ht : (∫ x, f x ∂μ) = ∫ x, g x ∂μ := by
    simpa using h (fun _ => Set.univ) (fun _ => MeasurableSet.univ)
  refine MeasurableSpace.induction_on_inter
    (C := fun t _ => (∫ x in t, f x ∂μ) = ∫ x in t, g x ∂μ)
    hc hp (by simp) ?_ ?_ ?_ s hs
  · rintro t ⟨a,_,U,hU,rfl⟩
    exact h (fun i => ⋂ _ : i ∈ a, U i) (fun i => MeasurableSet.iInter (hU i))
  · intro t h₁ h₂
    rw [setIntegral_compl (hm _ h₁) hf,setIntegral_compl (hm _ h₁) hg,ht,h₂]
  intro t hd ht' he
  have hu (n) := hm _ (ht' n)
  rw [integral_iUnion hu hd hf.integrableOn,integral_iUnion hu hd hg.integrableOn]
  exact tsum_congr he

theorem conditional (ha : ∀ i, A i ≤ m) (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ U : I → Set Ξ, (∀ i, MeasurableSet[A i] (U i)) →
      (∫ x in ⋂ i, U i, f x ∂μ) = ∫ x in ⋂ i, U i, g x ∂μ) :
    μ[f | ⨆ i, A i] =ᵐ[μ] μ[g | ⨆ i, A i] := by
  have hm := iSup_le ha
  by_cases ht : SigmaFinite (μ.trim hm)
  · refine ae_eq_condExp_of_forall_setIntegral_eq hm hg
      (fun _ _ _ => integrable_condExp.integrableOn) ?_
      stronglyMeasurable_condExp.aestronglyMeasurable
    intro s hs _
    rw [setIntegral_condExp hm hf hs]
    exact events ha hf hg h s hs
  rw [condExp_of_not_sigmaFinite hm ht,condExp_of_not_sigmaFinite hm ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint.Pi
