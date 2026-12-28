module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Divergence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Ratio

/-! # Mean divergence for the two branches of a local replacement

The two expressions are integrable under the experiment with only
the old magnetic answers active. The new output has already been
integrated out using its conditional density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

open UniqueCFT.Entropy
open Substitute (divergence bitCost)

variable {ν : Channel.State} {U J P Q : Finset Site} {D : Finset White.Tag}
    {A : Finset Tag} {j : Tag}

theorem cmi_divergence (hν : ResamplesWindow betaChi U ν) (X : ℝ)
    (hp : P ⊆ U) (hj : J ⊆ U) (hd : ∀ i ∈ D, i.1 ∈ U)
    (ha : ∀ j ∈ A, j.2.1 ⊆ U) (hq : Q ⊆ U \ (J ∪ P)) :
    let g := fun p => divergence (reference 2 Q)
      (nextDensity ν X U (J ∪ P) D A p Q) (nextDensity ν X U J D A p Q)
    Integrable g (law ν X A) ∧
      cmi (H ν X) (old (truth P)) (labels (White.labels J D) A) (old (truth Q)) =
        ∫ p, g p ∂law ν X A := by
  intro g
  have hh : Disjoint Q (J ∪ P) :=
    disjoint_left.mpr fun _ hi => (mem_sdiff.mp (hq hi)).2
  have h₀ := hh.mono_right (show J ⊆ J ∪ P from subset_union_left)
  have h₁ := (hh.mono_right (show P ⊆ J ∪ P from subset_union_right)).symm
  have h := average_cmi hν X (inside_truth.mpr hp) (inside_record hj hd ha)
    (inside_truth.mpr (hq.trans sdiff_subset)) (old_disjoint (truth_disjoint h₁))
    (refresh_fill Q) (refines_truth _ _)
  dsimp only at h
  simp only [logChange,truth_record,labels_right,conditional_fill ν X hd ha hh,
    conditional_fill ν X hd ha h₀] at h
  have he (p : Sample) (e : Pattern 2 Q) :=
    ratio_truth ν X U (J ∪ P) Q D A p e
  dsimp only at he
  have hc (p : Sample) := angleCost_eq ν X D A p hq
  dsimp only at hc
  simp only [he,hc] at h
  exact h

theorem cmi_bitCost (hν : ResamplesWindow betaChi U ν) (X : ℝ)
    (hp : P ⊆ U) (hj : J ⊆ U) (hd : ∀ i ∈ D, i.1 ∈ U)
    (ha : ∀ j ∈ A, j.2.1 ⊆ U) (hs : j.2.1 ⊆ U) (hn : j ∉ A) :
    let g := fun p => bitCost (prediction ν X U (J ∪ P) D A p j) (prediction ν X U J D A p j)
    Integrable g (law ν X A) ∧
      cmi (H ν X) (old (truth P)) (labels (White.labels J D) A) (fresh {j}) =
        ∫ p, g p ∂law ν X A := by
  intro g
  have hc : Inside U (fresh {j}) :=
    inside_fresh.mpr fun k hk => by rw [mem_singleton.mp hk]; exact hs
  have h := average_cmi hν X (inside_truth.mpr hp) (inside_record hj hd ha) hc
    (old_fresh ..) (bits_fresh White.base j) (refines_fresh _ j)
  dsimp only at h
  have he (p : Sample) (y : Relay.Bit) := ratio_fresh ν X U (J ∪ P) D hn p y
  dsimp only at he
  have hc' (p : Sample) :=
    bitCost_eq (prediction_bound ν X U (J ∪ P) D A p j) (prediction_bound ν X U J D A p j)
  simp only [logChange,truth_record,labels_right,conditional_replace ν X _ hd ha hn,he,hc'] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
