module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Replacement.Law
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Preserve the signed mass in the centered error, including for one additional bounded mark. The original exterior product is only required in fourth moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Replacement

open Finset PowerSeries WordJet TreeJet
open Actual.Ancestor (BoundedJet)
open Relay (center)
open Relay.Truncate (baseline)
open WordJet.Shield (average)
open UniqueCFT.Report (Law)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
open scoped Classical

variable {Ω I : Type} [Fintype Ω] [Fintype I] {Q : Model Ω} {T : Kernel Ω I}
    {k : ℕ} {A B D H : ℝ} {F G O Z : Ω → Direction}


theorem centered (hA : 0 ≤ A) (hq : Q.price (Kernel.reveal id) k 4 ≤ A^4)
    (ho : BoundedJet (baseline Q) k 4 B O) (hH : 0 ≤ H)
    (hz : ∀ i, testNorm k 1 (Z i) ≤ H)
    (hf : BoundedJet (baseline Q) k 2 D F) :
    testNorm k 1 (Q.law (O * (Z * center Q F))) ≤ 2*A^2*B*H*D := by
  have hu := unit hA hq
  have hv := weighted hA hq ho (Relay.Truncate.uniform (baseline Q) hH hz)
  have hw := single hA hq hf
  have hx := weighted hA hq ho (Relay.Truncate.uniform_mul hf hH hz)
  have hB := ho.nonneg
  have hD := hf.nonneg
  rw [← mul_assoc,Relay.center_pair,mul_comm F, mul_assoc O,mul_comm Z F]
  refine (map_sub_le_add ..).trans ((add_le_add
    ((map_mul_le_mul ..).trans (mul_le_mul hx hu (apply_nonneg ..) (by positivity)))
    ((map_mul_le_mul ..).trans (mul_le_mul hw hv (apply_nonneg ..) (by positivity)))).trans_eq ?_)
  ring

theorem change (hA : 0 ≤ A) (hq : Q.price (Kernel.reveal id) k 4 ≤ A^4)
    (ho : BoundedJet (baseline Q) k 4 B O) (hH : 0 ≤ H)
    (hz : ∀ i, testNorm k 1 (Z i) ≤ H)
    (hf : BoundedJet (baseline Q) k 2 D (F-G)) :
    testNorm k 1 (Q.law (O * (Z * center Q F)) -
      Q.law (O * (Z * center Q G))) ≤ 2*A^2*B*H*D := by
  rw [← Relay.Truncate.subtract,← mul_sub,← mul_sub,← Relay.Truncate.subtract_center]
  exact centered hA hq ho hH hz hf

theorem center_bound (hA : 0 ≤ A) (hq : Q.price (Kernel.reveal id) k 4 ≤ A^4)
    (hH : 0 ≤ H) (hf : ∀ i, testNorm k 1 (F i) ≤ H) (i : Ω) :
    testNorm k 1 (center Q F i) ≤ 2*A*H := by
  exact (map_sub_le_add ..).trans ((add_le_add
    ((map_mul_le_mul ..).trans (mul_le_mul (hf i) (unit hA hq) (apply_nonneg ..) hH))
    (single hA hq (Relay.Truncate.uniform (baseline Q) hH hf))).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Replacement
end
