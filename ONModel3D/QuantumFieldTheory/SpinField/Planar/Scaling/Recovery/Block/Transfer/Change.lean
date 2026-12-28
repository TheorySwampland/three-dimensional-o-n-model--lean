module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Transfer.Change.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Cost

/-! Compare conditional information with a log loss using an alternative
law before the wall is revealed. Only the previously unseen portion
of the wall is refreshed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Transfer.Change

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Scaling.Equator.Window
open Ramp Ramp.Budget.Trial
open Substitute (History Prior delta divergence divergence_nonneg)
open Magnetic (Sample On fill nextDensity)

variable {ν μ : Channel.State} {U J Z P W : Finset Site}
    {D : Finset White.Tag} {A : Finset Magnetic.Tag}

open UniqueCFT.Entropy
open Magnetic (old labels)

theorem bound (X : ℝ) (hν : ResamplesWindow betaChi U ν)
    (hμ : ResamplesWindow betaChi U μ) (hj : J ⊆ U) (hw : W ⊆ U)
    (hp : P ⊆ U \ (J ∪ W)) (hd : ∀ i ∈ D, i.1 ∈ U) (ha : ∀ k ∈ A, k.2.1 ⊆ U)
    (hi : Integrable (fun p => divergence (reference 2 P)
      (nextDensity ν X U (J ∪ W) D A p P) (nextDensity μ X U J D A p P))
      (Magnetic.law ν X A)) :
    cmi (Magnetic.H ν X) (old (truth W)) (labels (White.labels J D) A) (old (truth P)) ≤
      ∫ p, divergence (reference 2 P)
        (nextDensity ν X U (J ∪ W) D A p P) (nextDensity μ X U J D A p P)
        ∂Magnetic.law ν X A := by
  obtain ⟨ht,he⟩ := Magnetic.cmi_divergence hν X hw hj hd ha hp
  rw [he]
  have hz : W \ J ⊆ U \ J := sdiff_subset_sdiff hw (Subset.refl _)
  have hp' : P ⊆ U \ J := hp.trans (sdiff_subset_sdiff (Subset.refl _) subset_union_left)
  have h : J ∪ (W \ J) = J ∪ W := union_sdiff_self_eq_union
  rw [← h] at hp ht hi ⊢
  have w : History ν U J (W \ J) D A := ⟨hν,hj,hz,hd,ha⟩
  exact history X w ⟨hν,w.enlarged,hp,hd,ha⟩ ⟨hν,hj,hp',hd,ha⟩ ⟨hμ,hj,hp',hd,ha⟩ ht hi

theorem compare (X : ℝ) (hν : ResamplesWindow betaChi U ν)
    (hμ : ResamplesWindow betaChi U μ) (hj : J ⊆ U) (hw : W ⊆ U)
    (hp : P ⊆ U \ (J ∪ W)) (hd : ∀ i ∈ D, i.1 ∈ U)
    (hi : Integrable (fun p => divergence (reference 2 P)
      (nextDensity ν X U (J ∪ W) D ∅ p P) (nextDensity μ X U J D ∅ p P))
      (Magnetic.law ν X ∅)) :
    cmi (Magnetic.H ν X) (old (truth W)) (labels (White.labels J D) ∅) (old (truth P)) ≤
      ∫ p, divergence (reference 2 P)
        (nextDensity ν X U (J ∪ W) D ∅ p P) (nextDensity μ X U J D ∅ p P)
        ∂Magnetic.law ν X ∅ :=
  bound X hν hμ hj hw hp hd (by simp) hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Transfer.Change
