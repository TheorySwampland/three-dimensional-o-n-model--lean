module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Outward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Fit.Account

/-! Two disjoint panels screen the same thermal planar record.
Only the part of the record near the shells must agree with a rectangle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Retained

open Filter Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open UniqueCFT.Entropy
open NonGaussian (boxSum)
open Equator.Window.Ramp (Panel truth truth_disjoint)
open Equator.Window.Ramp.White (H)
open Equator.Loop.Time.Lower.Rectangle (outward_shells rectangular_of_agree subset_region)
open Planar.Recovery.Block
open Planar.Recovery.Block.Screen (region Separates)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)

theorem buffered_reports (β : Length.Band) {C r : ℕ} (hr : 1 ≤ r) {H₀ ε : ℝ}
    {A B Z : Finset Site} (e : Site × Site)
    (hroom : region A (800*r) ⊆ move 0 (box (C*r)))
    (hB : Disjoint (region A (800*r)) B)
    (hbase : Z ∩ region A (800*r) = (rect e \ (A ∪ B)) ∩ region A (800*r))
    (hscreen : ∀ T : Finset Site, T.card ≤ Cover.count C 400 →
      ∀ Z : Finset Site, Recovery.Relay.Screen.Rectangular T r Z →
        ∃ Y : Panel, Y.Fits (region T (2*r)) H₀ ∧ ∀ A B D : Finset Site, Separates T r A B D →
          cmi (H (XY.freeState β) (boxSum (XY.freeState β) r))
            (truth B) (truth Z ∪ Y.read) (truth A) ≤ ε) :
    let E := H (XY.freeState β) (boxSum (XY.freeState β) r)
    ∃ Y W : Panel, Y.Fits (region A (800*r)) H₀ ∧ W.Fits (region A (800*r)) H₀ ∧
      Disjoint Y.support W.support ∧
      cmi E (truth B) (truth Z ∪ Y.read) (truth A) ≤ ε ∧
      cmi E (truth B) (truth Z ∪ W.read) (truth Y.support) ≤ ε := by
  intro E
  have hA : A ⊆ move 0 (box (C*(400*r))) := by
    intro a ha
    have hav := hroom (subset_region A (800*r) ha)
    have hzero : a ∈ move a (box 0) := Cover.mem_cube.mpr fun _ => by simp
    exact Cover.add hav hzero (by
      simpa only [Nat.add_zero] using Nat.mul_le_mul_left C (show r ≤ 400*r by omega))
  obtain ⟨T,U,hT,hU,hTs,hUs,hd,hTv,hUv,hTr,hUr⟩ :=
    outward_shells (k := 100*r) (K := 400*r) (L := 400) e hA hr le_rfl
      (by omega) le_rfl le_rfl (by simpa only [show 2*(400*r)=800*r by omega] using hB)
  rw [show 2*(400*r)=800*r by omega] at hTv hUv
  obtain ⟨Y,hY,hYc⟩ := hscreen T hT Z (rectangular_of_agree hTv hbase hTr)
  obtain ⟨W,hW,hWc⟩ := hscreen U hU Z (rectangular_of_agree hUv hbase hUr)
  have hTB : Disjoint (region T (2*r)) B := hB.mono_left hTv
  have hsmall : cmi E (truth B) (truth Z ∪ W.read) (truth Y.support) ≤ ε := by
    apply le_trans _ (hWc _ _ _ hUs)
    rw [UniqueCFT.Entropy.cmi_symm E (truth B), UniqueCFT.Entropy.cmi_symm E (truth B)]
    exact (Opening.Block.Fit.submodular β (boxSum (XY.freeState β) r)).cmi_mono
      (image_subset_image hY.1) (Subset.refl _) (truth_disjoint hTB)
  exact ⟨Y,W,⟨hY.1.trans hTv,hY.2⟩,⟨hW.1.trans hUv,hW.2⟩,
    hd.mono hY.1 hW.1,hYc _ _ _ hTs,hsmall⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Retained
end
