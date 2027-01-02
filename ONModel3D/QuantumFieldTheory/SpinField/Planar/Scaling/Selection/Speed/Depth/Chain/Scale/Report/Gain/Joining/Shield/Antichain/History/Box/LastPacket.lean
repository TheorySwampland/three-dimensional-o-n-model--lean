module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Box.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.Decay.Limit
import Mathlib.Tactic.Ring

/-! A slot first activated at the terminal box can spend one full depth power. The cost still vanishes uniformly after division by the original pressure. -/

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

include hQ hv hq hw ha ht hD in
theorem packet_reserve {c₀ Z : ℝ} (c₁ : ℝ) (hc : c₀ < Z)
    (hb : 2 ≤ (width m:ℝ)) (h₁ : 1 < M) :
    ∀ᶠ n in atTop, t * R₀^(D n) ≤ 1 ∧
      (c₀ + (2:ℝ)^((C n).pieces (D n)).card * (c₁*(width m:ℝ)^(D n)) * (t * R₀^(D n))) /
        |(C n).pressure| ≤ Z := by
  have hm := Nat.zero_lt_of_lt h₁
  have hp := pressure_limit g l η W Q d pad K base p τ D k M q₁ K₀
    hQ hv hq hw ha ht hm hD
  have hv₀ := vanishing g D M hm hD t
  have hx := Shield.Terminal.Decay.rate_zero hb h₁ hD
  have hu := ((hx.const_mul ((2:ℝ)^(Precision.Circuit.labels H (box k)).card * c₁ * t)).const_add
    c₀).div hp.abs (abs_ne_zero.mpr one_ne_zero)
  rw [mul_zero,add_zero,abs_one,div_one] at hu
  filter_upwards [hv₀.eventually_le_const zero_lt_one,hu.eventually_le_const hc]
    with n hn hn'
  refine ⟨hn,?_⟩
  rw [Course.pieces,last]
  refine le_trans (le_of_eq ?_) hn'
  rw [Pi.div_apply,pow_one]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Box
end
