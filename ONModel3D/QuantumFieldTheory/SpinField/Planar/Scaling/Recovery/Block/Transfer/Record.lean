module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Reduction

/-! In the white experiment, previously disclosed spins may overlap the
terminal. Remove exactly this overlap before taking its posterior. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Transfer

open MeasureTheory Finset StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Window
open Ramp Ramp.Budget.Trial
open UniqueCFT.Entropy
open Magnetic (old labels)

theorem record (ν : Channel.State) (X : ℝ) (P J W : Finset Site) (Y : Panel) :
    cmi (Magnetic.H ν X) (old (truth W)) (labels (White.labels J Y.read.toRight) ∅)
      (old (truth (P \ J))) = cmi (White.H ν X) (truth P) (truth J ∪ Y.read) (truth W) := by
  have he : White.labels J Y.read.toRight = truth J ∪ Y.read := by
    ext i
    cases i <;> simp [White.labels,truth,Panel.read]
  have ht : truth (P \ J) ∪ truth J = truth P ∪ truth J := by
    rw [union_comm,← truth_union,union_sdiff_self_eq_union,truth_union,union_comm]
  simp only [labels,Magnetic.fresh,image_empty,union_empty,Magnetic.cmi_old,he]
  rw [cmi_symm]
  simp only [cmi,← union_assoc,ht]

theorem panel_inside {Y : Panel} {U : Finset Site} (hy : Y.support ⊆ U) :
    ∀ i ∈ Y.read.toRight, i.1 ∈ U := by
  intro i hi
  have hx : i.1 ∈ sites Y.read :=
    mem_image_of_mem (Sum.elim id Prod.fst) (mem_toRight.mp hi)
  rw [sites_read] at hx
  exact hy hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Transfer
