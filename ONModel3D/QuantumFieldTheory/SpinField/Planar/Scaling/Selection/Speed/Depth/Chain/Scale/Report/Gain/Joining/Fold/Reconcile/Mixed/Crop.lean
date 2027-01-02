module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Condition.Rule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Translate.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Still.Pair
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Translate products of two measured groups with a single cutoff on the whole scalar. Thirty-six moments suffice at the common exponential price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Mixed

open Critical Filter Finset Real TreeJet WordJet PowerSeries Reference
open Lag.Puncture
open Lag.Puncture.Condition (Strong Moderate Rule)
open Lag.Translate (Tracks)
open Fold.Density
open scoped Classical Topology

variable {Ω : Type} [Fintype Ω] {Q : Model Ω} {k j : ℕ} {D : ℝ}
    {F : Ω → Direction}

theorem order (hD : 0 < D) : Crop.extra (32*D) (4*D) 2 = 34 := by
  unfold Crop.extra
  rw [show (32*D+4*D/2)*(2:ℕ)/(4*D/2) = (34:ℝ) by
    rw [div_eq_iff (by positivity)]
    push_cast
    ring]
  norm_num

def clipped (k j : ℕ) (D : ℝ) (F : Ω → Direction) :=
  fun x => Crop.cut 1 (4*D) k j 0 (F x)

omit [Fintype Ω] in
theorem clipped_le (F : Ω → Direction) (x : Ω) :
    testNorm k 1 (clipped k j D F x) ≤ exp (4*D*j) := by
  simpa only [clipped,one_pow,mul_one] using Crop.cut_bound le_rfl (4*D) k j 0 (F x)

set_option maxHeartbeats 900000 in
theorem clipped_cost (hD : 0 < D) (hB : Condition.Budget Q k (exp (D*j)))
    (hF : Moderate Q k (exp (D*j)) F) :
    testNorm k 1 (Q.law F - Q.law (clipped k j D F)) ≤ exp (-(31*D)*j) := by
  let T : Kernel Ω Ω := Kernel.reveal id
  have hr : report T F = F := by rw [Kernel.report_reveal,Function.comp_id]
  have hv : (0:ℝ) ≤ D*j := mul_nonneg hD.le (Nat.cast_nonneg _)
  have hm := Condition.reveal_paid hF id F hr
  have he : Q.price (T.join T) k 2 ≤ exp (D*j)^2 :=
    (hB _ 2 (by omega)).trans (le_self_pow₀ (one_le_exp_iff.mpr hv) (by decide : 2 ≠ 0))
  have hh := Still.pairing (Q := Q) (f := F) (n := 0) (j := j) (M := 32*D)
    (g := (1 : Ω → Direction)) le_rfl (show 0 < 4*D by positivity)
    (by
      rw [order hD,one_pow,mul_one,show 4*D/2 = 2*D by ring,← exp_natCast_mul]
      refine le_trans hm (le_of_eq ?_)
      rw [← exp_natCast_mul]
      congr 1
      push_cast
      ring)
    (exp_pos _).le (zero_le_one : (0:ℝ) ≤ 1) he (fun _ => (test_one ..).le)
  rw [hr,Condition.report_one,mul_one,mul_one,Kernel.report_reveal,Function.comp_id] at hh
  refine hh.trans_eq ?_
  rw [Still.charge,one_pow,mul_one,mul_one,← exp_add]
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Mixed
end
