module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Panel.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual.Fee
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Growth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A panel between the inner cube and its own boundary

The remote reading is the first argument in the chain inequality.
This charges the information of the remote spins with the panel.
Changing the unit of precision then keeps the Gaussian experiment
itself unchanged.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer

open Critical NonGaussian Scaling.Equator.Window MeasureTheory StatisticalMechanics
open Stress.Fixed.Construction.Displacement InformationTheory UniqueCFT.Entropy
open Report.White.Predict (Coord collect noisy report_map report_joint)
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {X Z M : ℝ} {Y : Ramp.Panel} {A B : Finset Site}

theorem fee (hν : IsFreeBoundaryState betaChi ν) (hd : Disjoint Y.support B) (X : ℝ) :
    cmi (Ramp.White.table hν X).H (Ramp.truth B) (Ramp.truth ∅) Y.read ≤
      (panelCost ν X Y B).toReal := by
  have he : klDiv ((Ramp.White.law ν X).map
      (fun p => (collect Y p, LayerBridge.Exterior.read B p.1)))
      (((Ramp.White.law ν X).map (collect Y)).prod
        (ν.toMeasure.map (LayerBridge.Exterior.read B))) = panelCost ν X Y B := by
    rw [report_joint, report_map]
    rfl
  have hf := Recovery.Panel.panelCost_ne_top hν (Finset.Subset.refl _) hd X
  rw [← he] at hf ⊢
  exact Ramp.White.panelFee hν X B Y hf

theorem reverse (hν : IsFreeBoundaryState betaChi ν) {c : Site} {r : ℕ}
    (g : Ramp.Gap c r ∅) (hY : Y.support ⊆ g.band) (X : ℝ) :
    Report.Layer.cmi ν ∅ g.Q g.P ≤ (panelCost ν X Y g.Q).toReal +
      g.error (Ramp.White.table hν X) Y := by
  let T := Ramp.White.table hν X
  have h := Ramp.reveal T.ssa (Ramp.truth_read g.Q Y) (Ramp.truth g.P) (Ramp.truth ∅)
  rw [T.exact_cost, cmi_symm _ _ (Ramp.truth ∅ ∪ Y.read)] at h
  exact h.trans (add_le_add (fee hν (g.outside.mono_right
    (hY.trans Finset.sdiff_subset)).symm X) le_rfl)

def rescale (X Z : ℝ) (Y : Ramp.Panel) : Ramp.Panel :=
  ⟨Y.support,fun i => Y.weight i / X * Z⟩

theorem rescale_cost (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hZ : 0 < Z) (X : ℝ) (Y : Ramp.Panel) (B : Finset Site) :
    panelCost ν Z (rescale X Z Y) B = panelCost ν X Y B := by
  have he : noisy Z (rescale X Z Y) = noisy X Y := by
    funext p
    unfold noisy
    refine congrArg (p.2 + ·) ?_
    funext i
    change Real.sqrt (Y.weight i.1.val / X * Z / Z) * (p.1 i.1.val).val i.2 =
      Real.sqrt (Y.weight i.1.val / X) * (p.1 i.1.val).val i.2
    rw [mul_div_cancel_right₀ _ hZ.ne']
  unfold panelCost
  rw [he]
  rfl

theorem rescale_fits (hY : Y.Fits A M) (hX : 0 < X) (hZ : 0 < Z)
    {L : ℝ} (hl : Z ≤ L * X) : (rescale X Z Y).Fits A (M * L) := by
  refine ⟨hY.1,fun i hi => ?_⟩
  obtain ⟨hw,hu⟩ := hY.2 i hi
  change Y.weight i / X * Z ∈ Set.Icc 0 (M * L)
  refine ⟨by positivity, ?_⟩
  have hL := pos_of_mul_pos_left (hZ.trans_le hl) hX.le
  exact (mul_le_mul_of_nonneg_left hl (div_nonneg hw hX.le)).trans
    (by rw [mul_comm L, ← mul_assoc, div_mul_cancel₀ _ hX.ne']
        exact mul_le_mul_of_nonneg_right hu hL.le)

theorem compare_sum (hν : IsFreeBoundaryState betaChi ν) {r n : ℕ}
    (hr : 0 < r) (hn : n ≤ 3*r) :
    boxSum ν (2*(3*(4*n))) ≤ 36^2 * slidingConstant * boxSum ν (2*r) := by
  have h := Threshold.boxSum_scale hν (m := 2*r) (n := 36*(2*r)) (by omega) (by omega)
  refine (Threshold.boxSum_mono hν (show 2*(3*(4*n)) ≤ 36*(2*r) by omega)).trans ?_
  refine ((div_le_iff₀ (by positivity : (0:ℝ) < (↑(36*(2*r)) : ℝ)^2)).mp h).trans_eq ?_
  push_cast
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer
end
