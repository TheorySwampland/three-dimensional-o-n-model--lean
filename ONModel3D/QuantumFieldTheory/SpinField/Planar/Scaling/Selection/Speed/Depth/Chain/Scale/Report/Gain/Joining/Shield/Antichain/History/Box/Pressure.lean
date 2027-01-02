module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Box.Course
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.Limit
import Mathlib.Tactic.Linarith

/-! The same activity bound that pays for every update makes the pressure tend to one. Its reciprocal is needed only far enough along the actual sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Box

open Network Network.Flow Finset
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (index)
open Letter.Period.Magnetic.Report (zone)
open Letter.Period.Magnetic.Packing (Grid)
open Acceleration.Support (Space)
open Acceleration.Cluster (Scheme)
open Calibration.Parent (Length Entries)
open Precision.Circuit
open Precision.Circuit.Roster (Words)
open Precision.Partition (Objects)
open Translation.Packet (packets empty_packet)
open Turn.Draw (Marked)
open scoped Classical
attribute [local instance 2000] indexDecidable stopDecidable nodeDecidable

variable {κ B : Type} {F : Frame κ} {u v r H δ : ℝ} {m a j N : ℕ}
    {L : Experiment.Layout m} {A : Finset L.Index}
    {U V Y : Finset Site}

set_option maxHeartbeats 1200000

open Filter
open scoped Topology
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Report (vacuum)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision.Circuit.Exterior (Reading)
open Precision.Circuit.Board (pressure)
open Precision (Activity)
variable [Fintype B] (g : Scheme F u r H δ m a)
    (l : Length F u r δ) (η : Wide) (W : B → Slot.Mass F u)
    (Q : ∀ X, Space F (r*(1/2+δ)) r X →L[ℝ] ℝ)
    (d : ℕ → ℕ → Entries B F (r*(1/2+δ)) r)
    (pad : B) (K : ℕ → Rules B m) (base : Word B m → Law B) (p : Law B)
    (τ : ℝ) (D : ℕ → ℕ) (k M : ℕ) (q₁ K₀ : ℝ)
local notation "C" => course g l η W Q d pad K base p τ D k M q₁ K₀
local notation "R₀" => (((width m:ℝ)^M)⁻¹)

variable {o : F.Tables} {K₃ q t : ℝ}
    (hQ : ∀ X, Reading η o Placement.empty (Q X))
    (hv : ∑ y, W y = vacuum F u η)
    (hq : 1 ≤ q) (hw : Activity.size W ≤ K₃)
    (ha : ∀ n i, i ≤ D n → Precision.Fast.On q (Precision.Circuit.labels H (boxes m (D n) k i))
      (d n i) (t*(((width m:ℝ)^M)⁻¹)^i)) (ht : 0 ≤ t)
    (hM : 0 < M) (hD : Tendsto D atTop atTop)

include ha in
theorem terminal (n : ℕ) :
    Precision.Fast.On q (Precision.Circuit.labels H (box k)) (d n (D n)) (t*(((width m:ℝ)^M)⁻¹)^(D n)) := by
  exact (congrArg (fun X => Precision.Fast.On q (Precision.Circuit.labels H X) (d n (D n)) (t*(((width m:ℝ)^M)⁻¹)^(D n)))
    (boxes_top m (D n) k)).mp (ha n (D n) le_rfl)

include g hM hD in
theorem vanishing (b : ℝ) : Tendsto (fun n => b * R₀^(D n)) atTop (𝓝 0) := by
  have hw₀ : 1 < (width m:ℝ) := by linarith only [g.geometry.broad]
  have hl : R₀ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hw₀ hM.ne')
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
    (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) M)) hl
  simpa only [Function.comp_def,mul_zero] using (hp.comp hD).const_mul b

include hQ hv hq hw ha ht hM hD in
theorem pressure_limit :
    Tendsto (fun n => (C n).pressure) atTop (𝓝 1) := by
  refine Board.pressure_limit g l η W (Q (box k)) (hQ _) hv
    (fun n => d n (D n)) hq hw (.of_forall fun n => ?_) (.of_forall fun _ => ?_)
    (vanishing g D M hM hD t)
  · exact terminal d D k M ha n
  exact mul_nonneg ht (pow_nonneg (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _)) _)

include hQ hv hq hw ha ht hM hD in
theorem pressure_half : ∀ᶠ n in atTop, 1/2 ≤ (C n).pressure :=
  (pressure_limit g l η W Q d pad K base p τ D k M q₁ K₀ hQ hv hq hw ha ht hM hD).eventually_const_le (half_lt_self zero_lt_one)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Box
end
