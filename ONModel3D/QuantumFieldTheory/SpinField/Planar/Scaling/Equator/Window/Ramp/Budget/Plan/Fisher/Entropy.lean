module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Fisher.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Ratio
import Mathlib.Tactic.Ring

/-! # The information of a white panel after a magnetic prefix

In the difference of the two log densities the Gaussian reference
factor cancels. The two remaining terms are the output energies
before and after revealing the extra true spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Fisher

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open NonGaussian (betaChi)
open Budget.Trial Budget.Trial.Magnetic
open Stress.Fixed.Construction.Posterior.Precision (energy)

private theorem add_panel (J : Finset Site) (D : Finset White.Tag) (A : Finset Tag) (Y : Panel) :
    labels (White.labels J D) A ∪ old Y.read = labels (White.labels J (D ∪ Y.read.toRight)) A := by
  have he : Y.read.toRight.image Sum.inr = Y.read := by
    rw [panel_tags, Window.Bridge.tags_read]
  simp only [labels, White.labels, image_union, he, old_union]
  ac_rfl

variable {ν : Channel.State} {U J P : Finset Site} {D : Finset White.Tag} {A : Finset Tag}
    (X : ℝ) (Y : Panel)

theorem cmi_energy (hν : ResamplesWindow betaChi U ν) (hj : J ⊆ U) (hp : P ⊆ U)
    (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (hy : Y.support ⊆ U) (he : Disjoint D Y.read.toRight) :
    cmi (localH ν X U) (old (truth P)) (labels (White.labels J D) A) (old Y.read) =
      (∫ p, energy (state ν X U (J ∪ P) D A p) (input X Y) ∂Magnetic.law ν X A) -
        ∫ p, energy (state ν X U J D A p) (input X Y) ∂Magnetic.law ν X A := by
  have ht : Inside U (old Y.read) := by
    rw [inside_old,sites_read]
    exact hy
  have hb : (old (truth P) ∪ labels (White.labels J D) A ∪ old Y.read).toRight ⊆ A := by
    rw [truth_record, add_panel, labels_right]
  have hP := inside_truth.mpr hp
  have hA := inside_record hj hd ha
  rw [local_cmi _ _ hP hA ht, cmi_log X hν hP hA ht (old_disjoint (truth_read P Y)) hb,
    (energy_data X Y hν (union_subset hj hp) hd ha hy he).2.2,
    (energy_data X Y hν hj hd ha hy he).2.2,
    ← integral_sub (logPanel_integrable ν X Y (J ∪ P) hd ha he)
      (logPanel_integrable ν X Y J hd ha he)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  rw [Real.log_div (conditional_pos ..).ne' (conditional_pos ..).ne']
  simp only [truth_record,
    conditional, add_panel, likelihood_labels, logPanel]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Fisher
end
