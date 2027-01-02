module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Display
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Menu
import Mathlib.Tactic.Positivity

/-! A menu that represents low coordinates against the retained rows pays only for the selected sites. No bound on the ambient multilinear norm enters the estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask

open Finset hiding expect
open Reference
open Recovery.Letter (Word)
open Translation (Tilt)
open Precision.Chart (exposed)
open Calibration.Gap (Menu)
open scoped Classical

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m r : ℕ} {V : Finset Site} {T : Tilt (Word A m)} {τ K δ : ℝ}
    {E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (O : ContinuousMultilinearMap ℝ (fun _ : ↥V => E) ℝ) (q : ↥V → Word A m → E)

def outside (T : Tilt (Word A m)) (τ : ℝ) (i : ↥V) :=
  ∑ w, Precision.Chart.price T τ i.val w • q i w

omit [Nonempty A] [MeasurableSingletonClass A] in
theorem replace (T : Tilt (Word A m)) (τ : ℝ)
    (X : Finset (↥V)) (g : ↥V → Word A m → ℝ) (z : ↥V → E)
    (hz : ∀ y i, i ∈ X → O.toContinuousLinearMap y i (z i) =
      ∑ w, g i w * O.toContinuousLinearMap y i (q i w)) :
    O (fun i => if i ∈ X then z i else outside q T τ i) =
      O (fun i => ∑ w, blend T τ X g i w • q i w) := by
  refine Precision.Chart.replace_all O _ _ fun y i => ?_
  by_cases hi : i ∈ X
  · simpa only [ite_eq_left hi,map_sum,map_smul,smul_eq_mul,blend] using hz y i hi
  simp only [ite_eq_right hi,blend,outside]

variable (hq : ∀ x : ↥V → Word A m, O (fun i => q i (x i)) = exposed T τ V x)

include hq in
theorem menu (h : T.Disk δ K) (ht : |τ| < δ) (X : Finset (↥V))
    {P : E →L[ℝ] U} (M : Menu A m r P) (v : ↥V → U)
    (he : ∀ y i, i ∈ X → ∀ b, O.toContinuousLinearMap y i (M.J b) =
      ∑ w, M.probe w b * O.toContinuousLinearMap y i (q i w))
    {D : ℝ} (hD : 0 ≤ D) (hm : ∀ w, ‖M.probe w‖ ≤ D) :
    |O (fun i => if i ∈ X then M.J (v i) else outside q T τ i) / (T.partition τ).re| ≤
      (∏ i ∈ X, D * ‖v i‖) * 2^X.card := by
  rw [replace O q T τ X (fun i w => M.probe w (v i)) (fun i => M.J (v i))
    (fun y i hi => he y i hi _)]
  refine display_bound O q hq h ht X _ _ (fun _ _ => mul_nonneg hD (norm_nonneg _)) ?_
  intro i _ w
  rw [← Real.norm_eq_abs]
  exact ((M.probe w).le_opNorm (v i)).trans
    (mul_le_mul_of_nonneg_right (hm w) (norm_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask
end
