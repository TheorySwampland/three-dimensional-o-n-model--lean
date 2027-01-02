module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Coarse.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Box.Pressure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.Decay.Limit
import Mathlib.Tactic.Ring

/-! Use the remaining activity exponents of the same installed evolution. The terminal box and the pressure are unchanged. -/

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
    (hQ : ∀ X, Reading η o Letter.Period.Magnetic.Placement.empty (Q X))
    (hv : ∑ y, W y = vacuum F u η)
    (hq : 1 ≤ q) (hw : Activity.size W ≤ K₃)
    (ha : ∀ n i, i ≤ D n → Precision.Fast.On q (Precision.Circuit.labels H (boxes m (D n) k i))
      (d n i) (t*(((width m:ℝ)^M)⁻¹)^i)) (ht : 0 ≤ t)
    (hM : 0 < M) (hD : Tendsto D atTop atTop)

open Real (log)
open Precision.Circuit.Board (terminalRate)
open Shield.Terminal.Decay (rate_zero)
variable {k₁ : ℝ}
    (hpaid : ∀ n j, j < D n → ∀ {p' : Marked} {Y V Z' I : Finset Site},
      I ⊆ Transmit.target m Y p' →
      ∀ h' : p'.1 ∈ packets H (Board.available H (boxes m (D n) k j) V),
        Prune.Covered (A := boxes m (D n) k (j+1)) (M := Y) h' (d n j) pad (K n j)
          base (envelope m (M+32) q₁ K₀ j) k₁ (zone m τ) Z' I)

include hpaid in
theorem funded (n : ℕ) (A : Finset L.Index) : (C n).Funded A (D n) k₁ := by
  intro j hj V p' hp'
  exact Toll.budget pad (K n j) base hp' (d n j)
    (hpaid n j hj (p':=p') inter_subset_left hp') le_rfl

theorem relax_rate (hb : 2 ≤ (width m:ℝ)) (ht : 0 ≤ t)
    (h : ∀ n i, i ≤ D n → Precision.Fast.On q (labels H (boxes m (D n) k i))
      (d n i) (t*(((width m:ℝ)^(M+32))⁻¹)^i)) :
    ∀ n i, i ≤ D n → Precision.Fast.On q (labels H (boxes m (D n) k i))
      (d n i) (t*R₀^i) := by
  intro n i hi
  refine (h n i hi).mono (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _)) ?_ _) ht)
  exact inv_anti₀ (pow_pos (zero_lt_two.trans_le hb) M)
    (pow_le_pow_right₀ (one_le_two.trans hb) (Nat.le_add_right _ _))

include hD in
theorem coarse_remainder (hb : 2 ≤ (width m:ℝ)) (hm : 26 < M) (Z₀ K₃ t : ℝ) :
    ∀ᶠ n in atTop, ‖Q (box k)‖ * (((width m:ℝ)^26)^(D n) * Z₀) *
      (terminalRate F B η r K₃ H (box k) * (t*R₀^(D n))) ≤ 1 := by
  have h₀ := (rate_zero hb hm hD).const_mul (‖Q (box k)‖ * Z₀ * terminalRate F B η r K₃ H (box k) * t)
  rw [mul_zero] at h₀
  filter_upwards [h₀.eventually_le_const zero_lt_one] with n hn
  refine le_trans (le_of_eq ?_) hn
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Box
end
