module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Transfer.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Truth

/-! The conditional log loss computed in the comparison volume is a local
nonnegative function of the wall record. Its expectation in the original
state is controlled by the local density bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Transfer

open MeasureTheory Finset StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Window
open Ramp Ramp.Budget.Trial
open Ramp.Budget.Trial.Relay.Collar (Dominates)
open scoped ENNReal

variable {ν μ : Channel.State} {U V J W P : Finset Site} {M : ℝ}
    {D : Finset White.Tag} {A : Finset Magnetic.Tag}


open Shell.Fisher (priceOf measurable_priceOf priceOf_on priceOf_nonneg cmi_price)
open Magnetic (nextDensity old labels)
open Substitute (divergence)
open UniqueCFT.Entropy

theorem price (X : ℝ) (hM : 0 ≤ M) (hν : ResamplesWindow betaChi U ν)
    (hμ : ResamplesWindow betaChi U μ) (hv : U ⊆ V) (h : Dominates ν μ V M)
    (hw : W ⊆ U) (hj : J ⊆ U) (hp : P ⊆ U \ (J ∪ W))
    (hd : ∀ i ∈ D, i.1 ∈ U) (ha : ∀ k ∈ A, k.2.1 ⊆ U) :
    let f := fun p => divergence (reference 2 P)
      (nextDensity μ X U (J ∪ W) D A p P) (nextDensity μ X U J D A p P)
    Integrable f (Magnetic.law ν X A) ∧
      (∫ p, f p ∂Magnetic.law ν X A) ≤
        M * cmi (Magnetic.H μ X) (old (truth W)) (labels (White.labels J D) A) (old (truth P)) := by
  intro f
  obtain ⟨hi,he⟩ := cmi_price X hμ hj hw hp hd ha
  have ho : Magnetic.On U D A (priceOf μ X U J W P D A) := by
    intro p q h₁ h₂ h₃
    exact priceOf_on μ X hp hd ha p q (fun i h' => h₁ i (union_subset hj hw h')) h₂ h₃
  have heq : priceOf μ X U J W P D A = f := by
    funext p
    rw [priceOf,Magnetic.integral_reading_density μ X D A p hp]
    refine Eq.trans ?_ (Magnetic.angleCost_eq μ X D A p hp)
    exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
  rw [← heq,← he]
  exact mean_le X hM hν hμ hv h hd ha (measurable_priceOf μ X D A hp) ho
    (fun p => priceOf_nonneg μ X D A p hp) hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Transfer
end
