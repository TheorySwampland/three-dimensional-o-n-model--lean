module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Known
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Information
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Refinement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Submodular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Extra

/-! # Information remaining after a magnetic prefix

Every magnetic letter is generated from a subset of the future white
panel. The information of the full panel of true spins bounds the
expected divergence after any such prefix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Fisher

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open NonGaussian (betaChi)
open LayerBridge.Exterior (read)
open Budget.Trial
open InformationTheory
open scoped ENNReal

variable {μ : Channel.State} {V P W : Finset Site} {D : Finset Label}
    {A : Finset Magnetic.Tag}

theorem true_subset (hd : sites D ⊆ V) : D.toLeft ⊆ V :=
  fun _ hi => hd (mem_image_of_mem (Sum.elim id Prod.fst) (mem_toLeft.mp hi))

theorem white_subset (hd : sites D ⊆ V) : ∀ j ∈ D.toRight, j.1 ∈ V :=
  fun _ hj => hd (mem_image_of_mem (Sum.elim id Prod.fst) (mem_toRight.mp hj))

theorem information (X : ℝ) (hμ : ResamplesWindow betaChi V μ) (hp : P ⊆ V)
    (hw : W ⊆ V) (hd : sites D ⊆ V) (hpw : Disjoint P W)
    (ha : ∀ j ∈ A, j.2.1 ⊆ W) :
    (∫⁻ p, ∫⁻ e, klDiv
        ((Magnetic.refined μ X V D.toLeft D.toRight A p (P \ D.toLeft) e).toMeasure.map (read W))
        ((Magnetic.state μ X V D.toLeft D.toRight A p).toMeasure.map (read W))
      ∂Magnetic.reading μ X V D.toLeft D.toRight A p (P \ D.toLeft)
      ∂Magnetic.law μ X A) ≤ ENNReal.ofReal (cmi (Shell.H μ X V) (truth P) D (truth W)) := by
  have hp' : P \ D.toLeft ⊆ V := sdiff_subset.trans hp
  have hw' : W \ D.toLeft ⊆ V := sdiff_subset.trans hw
  have ha' (j) (hj : j ∈ A) : j.2.1 ⊆ V := (ha j hj).trans hw
  have he : Magnetic.Inside V (Magnetic.labels D A) :=
    Magnetic.inside_labels.mpr ⟨hd, ha'⟩
  refine (Shell.Fisher.expected_kl μ X hμ (true_subset hd) hp' (white_subset hd) ha'
    disjoint_sdiff hw (hpw.mono_left sdiff_subset)).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [Shell.labels_eq, ← Magnetic.local_cmi _ _ (Magnetic.inside_truth.mpr hp') he
    (Magnetic.inside_truth.mpr hw'), ← Magnetic.local_cmi_old]
  have hm := Magnetic.submodular hμ X
  refine (hm.cmi_mono (image_mono _ (image_mono _ (sdiff_subset :
    P \ D.toLeft ⊆ P))) (Subset.refl _) (Magnetic.old_disjoint
      (truth_disjoint (hpw.mono_right (sdiff_subset : W \ D.toLeft ⊆ W))))).trans ?_
  refine process hm (Magnetic.old_disjoint (truth_disjoint hpw)) (Magnetic.old_fresh _ _) ?_
  apply Magnetic.private_channels hμ X
  intro j hj
  have hs : Magnetic.support j ⊆ W := by
    rcases mem_union.mp hj with h|h
    · obtain ⟨k,hk,rfl⟩ := mem_image.mp h
      exact ha k hk
    obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
    exact singleton_subset_iff.mpr (mem_sdiff.mp hx).1
  exact fun x hx => mem_toLeft.mpr (mem_toLeft.mpr
    (mem_union_right _ (Magnetic.mem_old.mpr ((mem_truth _ _).mpr (hs hx)))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Fisher
end
