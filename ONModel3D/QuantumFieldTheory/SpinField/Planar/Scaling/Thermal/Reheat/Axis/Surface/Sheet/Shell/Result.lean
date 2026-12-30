module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Shell.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Shell.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Shell.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet
import Mathlib.Tactic.Linarith

/-! Chain the separated-cube estimate over both walls. The number
of pairs is absorbed by sixth-power decay at arbitrary mass. -/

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

theorem bound (htw : Current.BoundedTwist) : Block := by
  classical
  obtain ⟨C,hC,h⟩ := Far.estimate htw 14 1
  obtain ⟨D,hD,h₀⟩ := small 100
  refine ⟨max D (2000^6 * C),hD.trans (le_max_left ..),?_⟩
  intro β t R o hR ht J P T hj ho hp hT hd hPJ _
  let _ := Detect.Row.of_band β
  rcases le_total R 100 with h'|h'
  · exact (h₀ β hR h' ht hj hp hT hd hPJ).trans (le_max_left ..)
  have hβ := m_nonneg (Length.in_band β.property)
  obtain ⟨n,r,q,s⟩ := scale β hβ h'
  let A := edge o (R-1)
  let B := edge o (2*R)
  let V := move o (box (2*R+1))
  let U := move o (box (4*R))
  have ha : A ⊆ move o (box (3*R)) := sdiff_subset.trans (cube_mono (by omega))
  have hb : B ⊆ move o (box (3*R)) := sdiff_subset.trans (cube_mono (by omega))
  obtain ⟨I,hi,hI,hE,he⟩ := cover s ha
  obtain ⟨K,hk,hK,hF,hf⟩ := cover s hb
  have hu : neighborhood U ⊆ box t :=
    (neighbor_ball o (4*R)).trans ((cube_mono (by omega)).trans ht)
  have hw := (subset_neighborhood U).trans hu
  have hw₁ : move o (box (3*R)) ⊆ U := cube_mono (by omega)
  have ha₁ : A ⊆ U := ha.trans hw₁
  have hb₁ : B ⊆ U := hb.trans hw₁
  have hj₁ : J ∩ V ⊆ U := inter_subset_right.trans (cube_mono (by omega))
  have hr : Covered 14 1 (J ∩ V ∪ A ∪ B) :=
    join (join (ho.mono inter_subset_left) (covered o (R-1))) (covered o (2*R))
  have hbound := cancel (show 0 ≤ (n:ℝ) * Thermal.m β by positivity) hC (Nat.cast_nonneg _) hi hk
  refine (faces β hR ht hj hp hT hd).trans ?_
  refine le_trans (chain he hf ?_) (hbound.trans (le_max_right ..))
  intro c hc d hdc E hEA F hFB
  have h₁ : move c (box (20*r)) ⊆ U := room s (hI hc)
  have h₂ : move d (box (20*r)) ⊆ U := room s (hK hdc)
  have h₃ := union_subset (union_subset hj₁ (hEA.trans ha₁)) (hFB.trans hb₁)
  have h₄ : Covered 14 1 (J ∩ V ∪ E ∪ F) :=
    hr.mono (union_subset_union (union_subset_union (Subset.refl _) hEA) hFB)
  have h₅ : piece A r c ⊆ U := inter_subset_left.trans ha₁
  have h₆ : piece B r d ⊆ U := inter_subset_left.trans hb₁
  rw [total_cmi β (h₃.trans hw) (h₅.trans hw) (h₆.trans hw)]
  exact h β _ (Detect.Row.of_band β) s.start s.lower s.mass
    (h₁.trans hw) (h₂.trans hw) (spread s (hE c hc) (hF d hdc))
    ((cube_mono (by omega)).trans h₁) ((cube_mono (by omega)).trans h₂)
    hu h₃ h₄ inter_subset_right inter_subset_right

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Shell
end
