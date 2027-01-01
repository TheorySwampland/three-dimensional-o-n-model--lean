module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle.Domain

/-! Carry the actual registered arm sum, vacuum subtraction and coefficient array through the width change. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare

open MeasureTheory Network Network.Flow
open Letter.Period.Magnetic (N)
open Acceleration.Start (damp damp_bound measurable_damp width width_step width_lower
  width_upper width_zero drop Source Channel)
open Acceleration.Support (Fiber Space)
open scoped Classical
variable {κ : Type} {F : Frame κ} {u r B : ℝ} {X : Finset Site}
    {η θ a b : Wide} {l k m n : ℕ}
    (D : Bare F u r X η θ B)
open Acceleration.Start.Local (Row)
open Slot (price_pos)
variable {w : Fiber F u r X} {P : Wide → N (Site × Fiber F u r X)}
    {C : ℝ}
open Acceleration.Start.Local
variable {U T b₀ : ℝ} (p : Acceleration.Start.Local.Placement F u r U T b₀)

theorem Balance.scalar (h : Balance w P) (c : ℝ) : Balance w (fun a => c • P a) := by
  intro a b h₀
  rw [map_smul,h a b h₀,smul_comm]

theorem inward_balance (i : Fin F.ends.count) (w : Fiber F u r X) :
    Balance w (fun a => (p.inward X i a).run w) :=
  Balance.rows (fun a n => (p.piece X i a n).row) (arm_hasSum F i T b₀ r)
    (piece_balance p i w)

theorem signed_balance (v : Fin F.ends.count → ℝ) (c : ℝ) (w : Fiber F u r X) :
    Balance w (fun a => (p.signed X a v c).run w) := by
  let R := fun (a : Wide) (i : Fin F.ends.count) => (p.inward X i a).scaleBy (v i)
  have h₁ := Balance.rows (w := w) R (hasSum_fintype _)
    (fun i => (inward_balance p i w).scalar (v i))
  exact h₁.add ((subtract_balance p w).scalar (-c))

open Precision.Count (Connected)
variable {M H c : ℝ} (d : Coefficients F M)

theorem discounted (hc : 1 ≤ c) (h : η.val < θ.val) (hx : Connected H X) :
    ((Rooted.discounted h p hc d H).atSupport X hx).Natural := by
  intro a b _ h₀ _ j w
  rw [Rooted.discounted_run,Rooted.discounted_run]
  exact (signed_balance p (d.arm j) (d.vacuum j) w).reduce hc (Row.depth w) a b h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare
end
