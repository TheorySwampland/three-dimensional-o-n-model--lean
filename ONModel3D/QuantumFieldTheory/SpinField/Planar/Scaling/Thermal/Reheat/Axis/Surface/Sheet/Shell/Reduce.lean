module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Shell.Record
import Mathlib.Tactic.Linarith

/-! After an exact record, only the inner and the outer faces of
the separating annulus need to be compared. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Shell

open Filter MeasureTheory Finset StatisticalMechanics
open Equator.Prior.Sheet (Covered Graph cube_mono window)
open Equator.Window.Bridge (in_cube)
open Equator.Window.Ramp (neighbor_ball)
open UniqueCFT.Entropy (cmi cmi_symm cmi_chain Submodular)
open Stress.Fixed.Construction.Displacement.Report

variable {R r n t k l : ℕ} {o c d : Site} {A B J P T U V : Finset Site}

theorem faces (β : ℝ) (hR : 1 ≤ R) (hn : move o (box (8*R)) ⊆ box n)
    (hj : J ⊆ box n) (hp : P ⊆ move o (box R)) (ht : T ⊆ box n)
    (hd : Disjoint T (move o (box (2*R)))) :
    Equator.Prior.cmi (sample β n) J P T ≤
      cmi (total β n) (edge o (R-1)) (J ∩ move o (box (2*R+1))) (edge o (2*R)) := by
  let X := move o (box R)
  let Y := move o (box (R-1))
  let V := move o (box (2*R))
  let W := move o (box (2*R+1))
  let K := J ∩ W
  let B := edge o (2*R)
  have hV : X ⊆ V := cube_mono (by omega)
  have hW : W ⊆ box n := (cube_mono (by omega)).trans hn
  have hx : X ⊆ box n := (cube_mono (by omega)).trans hn
  have hy : Y ⊆ X := cube_mono (by omega)
  have hk : K ⊆ box n := inter_subset_left.trans hj
  have hb : B ⊆ box n := sdiff_subset.trans hW
  have hD : Disjoint X B := disjoint_sdiff.mono_left hV
  refine (reduce β (neighbor_ball o (2*R)) hW hj (hp.trans hV) ht hd).trans ?_
  change Equator.Prior.cmi (sample β n) K P B ≤ _
  rw [← total_cmi β hk (hp.trans hx) hb]
  refine ((total_submodular β n).cmi_mono hp (Subset.refl B) hD).trans ?_
  have h₁ : edge o (R-1) = X \ Y := by
    rw [edge,Nat.sub_add_cancel hR]
  have h₂ : neighborhood Y ⊆ Y ∪ (K ∪ X \ Y) := by
    have h := neighbor_ball o (R-1)
    rw [Nat.sub_add_cancel hR] at h
    refine h.trans ?_
    rw [union_left_comm,union_sdiff_of_subset hy]
    exact subset_union_right
  have hz : cmi (total β n) Y (K ∪ X \ Y) B = 0 := by
    have hK := union_subset hk (sdiff_subset.trans hx : X \ Y ⊆ box n)
    rw [total_cmi β hK (hy.trans hx) hb]
    exact cmi_zero β hK (hy.trans hx) hb h₂ (Subset.refl _) (hD.symm.mono_right hy)
  have he := cmi_chain (total β n) B K (X \ Y) Y
  rw [sdiff_union_of_subset hy,cmi_symm _ B _ Y,hz,add_zero,cmi_symm _ B _ X,
    cmi_symm _ B _ (X \ Y)] at he
  rw [h₁]
  exact he.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Shell
end
