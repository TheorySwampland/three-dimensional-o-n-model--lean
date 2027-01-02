module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Arrival.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Envelope

/-! The envelope used by the antichain estimate pays for every new activity and every chosen row change at once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Arrival

open Finset Acceleration Calibration Turn
open Register (Packet)
open Cluster (site)
open Translation.Packet (packets mem_packets)
open Board (available vacant touches rests)
open Roster (Words retained)
open Raise (Touched Record)
open Network Network.Flow
open Parent (Entries)
open Support (Space)
open Letter.Period.Magnetic.Packing (Grid)
open Regroup (options mem_options discarded)
open Draw (Marked)
open Transmit (target retain Scope)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open scoped Classical

variable {C : Type} [Fintype C] {H : ℝ} {m : ℕ} {J : Finset (Grid m)}
    {U B A Z M X : Finset Site} {p : Marked}
    (v : ↥(options m (A \ M) p)) (pad : C)
    (P : Site → Word C m → Law C) (K : Word C m → Law C)

local notation "R₀" => retained J Z p v
local notation "M₀" => target m M p
local notation "L₀" => (fun _ : Site => K)
local notation "D₀" => discarded m p v.val
local notation "E₀" => Raise.marked (target m M p) (discarded m p v.val)
set_option maxHeartbeats 1100000
open Real (exp)
variable {κ : Type} {F : Frame κ} {r u : ℝ} {k t : ℝ}
    (d : Entries C F u r) (w : Finset Site → ℝ)

local notation "s₀" => Register.size (Sigma.fst p)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Shield.Frontier.Letter.Physical.TreeLaw.Stop (envelope envelope_pos)

variable {i N : ℕ} {q q₁ L T c : ℝ} {S : Finset (Finset Site)} (hp : Packet H p.1)
local notation "W₀" => envelope m N q₁ L i
local notation "R₁" => (((width m:ℝ)^N)⁻¹)
local notation "X₁" => (fun v : ↥(options m (A \ M) p) => Touched C (active hp v))

theorem normalized (ha : Fast.On q S d (T * R₁^i))
    (ht : 0 ≤ T) (hc : 0 ≤ c) (hq₁ : 0 < q₁) (hk : 0 ≤ k) (hq : exp k * q₁ ≤ q)
    (hL : 0 < L) (hl : 2 * exp k * max 1 c * T ≤ L)
    (hS : p.1 ⊆ S)
    (hP : ∀ y ∈ A, ∀ z, ∑ a, |(P y z).mass a - (K z).mass a| ≤ c * (T * R₁^i))
    (x : ∀ v : ↥(options m (A \ M) p), Touched C (active hp v) → Words C (retained J Z p v)) :
    (∑ v, ∑ y, ∑ a, |scalar v pad P K W₀ J (x v y) a| * amount d (active hp v) y) ≤
      exp (-k * (s₀:ℝ)) := by
  have hr := Register.width_real m
  have hs : 0 ≤ T * R₁^i := by positivity
  refine all_fields pad P K d W₀ hp (envelope_pos hq₁ hL) (mul_nonneg hc hs) hP ?_ x
  intro v X hX
  have hb := covered (c := c) d v ha hs hq₁ hk hq hS hX
  exact discount (hp.connected X hX).1 hq₁ hb (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hl (by positivity))

def reserve (k c T : ℝ) := 2 * exp k * max 1 c * T + 1

theorem reserve_pos (ht : 0 ≤ T) : 0 < reserve k c T := by
  unfold reserve
  have he : 0 ≤ max 1 c := zero_le_one.trans (le_max_left ..)
  positivity

theorem reserve_le (k c T t : ℝ) :
    2 * exp k * max 1 c * (T * ‖t‖) ≤ reserve k c T * ‖t‖ := by
  rw [← mul_assoc,reserve,add_mul,one_mul]
  exact le_add_of_nonneg_right (norm_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Arrival
end
