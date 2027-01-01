module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Envelope
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Pass from the actual interior cells to the two common-chart hypotheses for all sufficiently large volumes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


variable {m : ℕ} {H r u δ : ℝ} {S P D T : Finset (Finset Site)}
    {C : Finset (Finset (Finset Site))} {Y : Finset Site}

open Vacuum (available distant)
variable {M : Finset Site}

open Shield.Frontier.Letter (Mesh Register)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision.Count (Connected)
open Real (exp)

open Vacuum (hits edges)
open Shield.Frontier.Letter (Attached)
variable {j k p : ℕ} {V : Finset (Finset Site)} {X : Finset Site}

open Vacuum (pieces)
variable {ℓ n : ℕ} {U U' : ℕ → Finset Site}

variable {D' : Finset (Finset Site)} {a e h : ℕ} {f g : Leaf} {B b c : ℝ}

open Filter
local notation "base" => (width m : ℝ)
variable {N : ℕ} {x : Site}

def Interior (m N : ℕ) (U : ℕ → Finset Site) : Prop :=
  ∀ j, 1 ≤ j → j ≤ N/4+1 → contains (U j) ((width m:ℝ)^(N-j)/8)

theorem interior_bound (g : Geometry m H r u δ) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ n, 8*n ≤ N → ∀ j ≤ N/4+1,
      extent m H k n ≤ base^(N-j)/8 := by
  have hb : 1 < base := by linarith only [g.broad]
  have hd : Tendsto (fun N : ℕ => N/2) atTop atTop :=
    tendsto_atTop.2 fun i => (eventually_ge_atTop (2*i)).mono fun _ h => by omega
  have ht := (tendsto_pow_atTop_atTop_of_one_lt hb).comp hd
  filter_upwards [extent_bound g k,ht.eventually (eventually_ge_atTop 8),eventually_ge_atTop 2]
    with N hN ht' hl n hn j hj
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<8)]
  apply le_of_mul_le_mul_left _ (pow_pos (zero_lt_one.trans hb) j)
  rw [← mul_assoc,← pow_add,Nat.add_sub_of_le (show j ≤ N by omega)]
  refine le_trans (mul_le_mul (hN n hn j hj) ht' (by norm_num) (by positivity)) ?_
  change base^(N/2)*base^(N/2) ≤ base^N
  rw [← pow_add]
  exact pow_le_pow_right₀ hb.le (by omega)

theorem interior_room (g : Geometry m H r u δ) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ n, 8*n ≤ N → ∀ ℓ ≥ N, ∀ U : ℕ → Finset Site,
      Interior m ℓ U →
      contains (U 1) (extent m H k n) ∧ Room m H (envelope m H k n) k U 1 (N/4) := by
  obtain ⟨N₀,h⟩ := eventually_atTop.1 (interior_bound g k)
  filter_upwards [eventually_ge_atTop N₀] with N hN n hn ℓ hℓ U hU
  have hc (j : ℕ) (hp : 1 ≤ j) (hj : j ≤ 1 + N/4) : contains (U j) (extent m H k n) :=
    fun x hx => hU j hp (by omega) x (hx.trans (h ℓ (hN.trans hℓ) n (hn.trans hℓ) j (by omega)))
  exact ⟨hc 1 le_rfl (by omega),(envelope_bounds g k n).1,fun i hi => hc i hi.le⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
