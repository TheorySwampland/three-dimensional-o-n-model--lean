module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Truncate.Center
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Take fourth moments of both the exact density and the unchanged product before multiplying by the second moment of the charge remainder. -/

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


theorem density (hA : 0 ≤ A) (hq : Q.price (Kernel.reveal id) k 4 ≤ A^4) :
    BoundedJet (baseline Q) k 4 A (Q.tilt (Kernel.reveal id)) := by
  refine ⟨hA,?_⟩
  rw [Model.price,moment,Relay.Truncate.charge_id] at hq
  refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (Q.positive i).le) hq
  dsimp only
  rw [abs_of_nonneg (apply_nonneg ..)]
  exact pow_le_pow_left₀ (apply_nonneg ..) (le_add_of_nonneg_left zero_le_one) _

theorem weighted (hA : 0 ≤ A) (hq : Q.price (Kernel.reveal id) k 4 ≤ A^4)
    (ho : BoundedJet (baseline Q) k 4 B O)
    (hf : BoundedJet (baseline Q) k 2 D F) :
    testNorm k 1 (Q.law (O*F)) ≤ A*B*D := by
  have he : Q.law (O*F) = average univ (baseline Q).mass
      (fun i => Q.tilt (Kernel.reveal id) i * O i * F i) := by
    have hv := Q.measured (Kernel.reveal id) (O*F)
    rw [Kernel.report_reveal,Function.comp_id,Relay.Truncate.charge_id] at hv
    simpa only [average,Relay.Truncate.baseline,Pi.mul_apply,mul_assoc] using hv
  rw [he]
  exact (((density hA hq).product (r := 2) ho).product (r := 1) hf).average_le

theorem uniform (Q : Model Ω) (hH : 0 ≤ H) (ho : ∀ i, testNorm k 1 (O i) ≤ H) :
    BoundedJet (baseline Q) k 4 H O :=
  Moment.uniform _ _ hH fun i => (abs_of_nonneg (apply_nonneg ..)).trans_le (ho i)

theorem single (hA : 0 ≤ A) (hq : Q.price (Kernel.reveal id) k 4 ≤ A^4)
    (hf : BoundedJet (baseline Q) k 2 D F) :
    testNorm k 1 (Q.law F) ≤ A*D := by
  have hu := uniform (O := (1 : Ω → Direction)) (k := k) Q zero_le_one
    (fun _ => (test_one ..).le)
  simpa only [one_mul,mul_one] using weighted hA hq hu hf

theorem unit (hA : 0 ≤ A) (hq : Q.price (Kernel.reveal id) k 4 ≤ A^4) :
    testNorm k 1 (Q.law 1) ≤ A := by
  simpa only [mul_one] using single hA hq
    (Relay.Truncate.uniform (F := (1 : Ω → Direction)) (k := k) (baseline Q)
      zero_le_one (fun _ => (test_one ..).le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Replacement
end
