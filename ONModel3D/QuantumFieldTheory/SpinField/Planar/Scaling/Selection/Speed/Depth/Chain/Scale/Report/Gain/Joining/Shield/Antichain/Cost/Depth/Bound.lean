module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Cost.Depth.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Cost.Advance

/-! Use the same physical budget for the geometric antichain cost and the fixed-layer chart. The former also reserves one width factor at each nonempty arrival level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Toll

open Finset Turn
open Real (exp log)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Acceleration.Register (Packet size width_real)
open Precision.Circuit
open Draw (Marked)
open scoped Classical
variable {m M i j l : ℕ} {H K k q : ℝ} {p : Marked}
local notation "W" => (width m:ℝ)
set_option maxHeartbeats 900000

open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Roster (Words)
open Regroup (options)
open Letter.Period.Magnetic.Packing (Grid)
variable {B : Type} [Fintype B] {A U X I : Finset Site} {J : Finset (Grid m)}
    (v : ↥(options m (A \ U) p)) (pad : B) (P : Site → Word B m → Law B)
    (Q : Word B m → Law B)

open Network Network.Flow
open Calibration.Parent (Entries)
open Translation.Packet (packets mem_packets)
variable {κ : Type} {F : Frame κ} {δ r : ℝ} {Y Z : Finset Site}
    (hp : p.1 ∈ packets H (Board.available H Y Z)) (d : Entries B F (r*(1/2+δ)) r)

variable {b a r₀ : ℝ}

def price (m : ℕ) (a : ℝ) (i : ℕ) (p : Marked) := a + toll m i p

theorem floor (ha : r₀ * (3+2*Join.allowance H J) ≤ a) (i : ℕ) (p : Marked) :
    r₀ * (3+2*Join.allowance H J) ≤ price m a i p :=
  ha.trans (le_add_of_nonneg_right (toll_nonneg ..))

theorem earned (h : Prune.Covered (A := A) (M := U) hp d pad P Q
      (envelope m (M+l) q K i) k J X I)
    (hk : b*Join.allowance H J + a ≤ k) :
    Prune.Covered (A := A) (M := U) hp d pad P Q (envelope m M q K i)
      (b*Join.allowance H J + price m a (l*i) p) J X I := by
  refine budget pad P Q hp d h ?_
  rw [price,← add_assoc]
  exact add_le_add_left hk _

theorem at_level (h : Prune.Covered (A := A) (M := U) hp d pad P Q
      (envelope m M q K i) k J X I)
    (hk : b*Join.allowance H J + a ≤ k) :
    Prune.Covered (A := A) (M := U) hp d pad P Q (envelope m M q K i)
      (b*Join.allowance H J + a) J X I :=
  weaken pad P Q hp d h hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Toll
end
