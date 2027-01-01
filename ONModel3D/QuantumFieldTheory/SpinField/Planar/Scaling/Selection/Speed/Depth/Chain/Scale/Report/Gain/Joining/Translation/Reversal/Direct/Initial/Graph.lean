module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Trial
import Mathlib.Tactic.Positivity

/-! The unmarked observation on one support is an absolutely summable series in the original tracked measure space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Filter Network Network.Flow MeasureTheory
open scoped Classical Topology
open Scaling.Selection.Letter.Period.Magnetic (N)
open Route.Trace (State Kernels record tracked measurable_tracked forget measurable_forget)
open Shield.Zoom (Columns)
open Acceleration.Support (unit)
open Translation (Tilt)
open Real (exp)

variable {κ : Type} {F : Frame κ} {η θ a b : Wide} {B : ℝ}
    {A I Z : Type} [Fintype A] [MeasurableSpace A] [Nonempty A]
    [Fintype I] [DecidableEq I] [Fintype Z]
    {u r C K : ℝ} (Z₀ : Tilt A) (b₀ : Columns A F u r θ) (z : Z)
    (P : Kernels I Z F u r Z₀.zone η θ B C K)
    (R : Reading (Label.State I Z F u r Z₀.zone))
    {t L δ : ℝ} {U X : Finset Site}
    (d : Crops (record P) tracked (Label.start z,∅,unit F u r Z₀.zone))
    (hη : η.val < b.val) (hb : b.val < θ.val)

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000


def row (U : Finset Site) (t : ℝ) (X : Finset Site) :=
  ((record P).tighten hη hb).activation
    (atoms Z₀ 1 U (spread Z₀ (b₀.source I z Z₀.zone)) t) tracked measurable_tracked X

def unmarkedGraph (U : Finset Site) (t : ℝ) (X : Finset Site) :=
  N.reindex forget measurable_forget (∑' j, t^j • row Z₀ b₀ z P hη hb U t X j)

theorem row_order (hu : U ⊆ Z₀.zone) (t : ℝ) {j : ℕ} (hj : j < X.card) :
    row Z₀ b₀ z P hη hb U t X j = 0 :=
  active_zero (source_narrow b₀ I z Z₀ P hu hη hb) measurable_tracked
    (narrow_tracked Z₀ P hη hb) hj

include d in
theorem row_summable (hu : U ⊆ Z₀.zone) (ht : Z₀.Disk δ L) (hz : |t| < δ)
    (hc : (((record P).tighten hη hb).majorant
      (exp θ.val*seedCost (∑ i, ‖b₀.column i‖) L)^2)*|t| ≤ 1/2) :
    ∀ X ⊆ Z₀.zone, Summable (fun j => ‖t^j • row Z₀ b₀ z P hη hb U t X j‖) := by
  intro X hX
  have hp := uniform_price (d.tighten hη hb) (source_narrow b₀ I z Z₀ P hu hη hb)
    measurable_tracked (narrower (Route.Trace.closed P) hη hb) (narrow_tracked Z₀ P hη hb)
    ht hz (sum_nonneg fun i _ => norm_nonneg (b₀.column i))
    (inactive Z₀ b₀ z P d hη hb hu t) X hX
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun j => ?_) (hasSum_geometric_two.summable.mul_left (exp b.val))
  rw [norm_smul,norm_pow,Real.norm_eq_abs,mul_comm]
  refine (mul_le_mul_of_nonneg_right (hp j) (by positivity)).trans ?_
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc _) (Real.exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
