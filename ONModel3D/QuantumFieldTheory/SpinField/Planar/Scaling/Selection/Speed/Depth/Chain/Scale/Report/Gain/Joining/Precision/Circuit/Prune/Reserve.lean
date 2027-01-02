module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Bill

/-! Absorb the exact cost of ordinary letters and earlier activations in the geometric credit of a retained history. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune

open Finset Acceleration Calibration Turn
open Register (Packet)
open Cluster (site)
open Translation.Packet (packets mem_packets)
open Board (available vacant touches rests)
open Roster (Words retained coreSites)
open Raise (Touched Record)
open Letter.Period.Magnetic.Packing (Grid)
open Regroup (options mem_options discarded)
open Draw (Marked)
open Transmit (target Scope)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open scoped Classical

variable {C : Type} {H : ℝ} {m : ℕ} {J : Finset (Grid m)}
    {U B A Z M X Y I V : Finset Site} {p : Marked} {D : Finset (Finset Site)}
    (s : Scope m U A B Z M) (hp : p.1 ∈ packets H (available H U B))
    (v : ↥(options m (A \ M) p)) (hI : I ⊆ target m M p)

local notation "R₀" => retained J Z p v
local notation "M₀" => target m M p
local notation "D₀" => discarded m p v.val
set_option maxHeartbeats 1100000
local notation "X₀" => place J Z I p v
open Network Network.Flow
open Letter.Period.Magnetic
open Slot (Mass Room)
open Support (Space)
open Parent (Length Entries)
open Initial.Place (Invariant)
open Exterior (Reading Separation)
variable {κ : Type} {F : Frame κ} {n : ℕ} {u r δ : ℝ} {o : F.Tables}
    (g : Cluster.Scheme F u r H δ m n) (l : Length F u r δ)
    (prior : Words C B → Space F (r*(1/2+δ)) r B)
    (d d' : Entries C F (r*(1/2+δ)) r) (W : C → Mass F u)
    [Fintype C] (pad : C) (P : Site → Word C m → Law C) (K : Word C m → Law C)
local notation "v₀" => r*(1/2+δ)
variable (η : Wide) (w : Finset Site → ℝ)
local notation "D₁" => Arrival.active (And.right (mem_packets.mp hp)) v
local notation "U₀" => vacant (place J Z I p v) B (Subtype.val v)
open Real (exp)
open Arrival (active amount amount_nonneg)
local notation "V₀" => options m (A \ M) p

variable {T R : ↥(options m (A \ M) p) → Finset Site}
    (h : ∀ v : ↥(options m (A \ M) p),
      Division (Board.vacant (place J Z I p v) B v.val) (T v) (R v))
    (z : Words C B) (cost : ↥(options m (A \ M) p) → ℝ)
    {k G : ℝ}

local notation "s₀" => Register.size (Sigma.fst p)
local notation "D₂" => And.right (mem_packets.mp hp)
variable (changed : ↥(options m (A \ M) p) → ℕ)
    {b r₀ r₁ t g₀ : ℝ}

def extra (changed : ↥(V₀) → ℕ) (b r₁ g₀ : ℝ) (v : ↥(V₀)) :=
  exp (b * ((changed v:ℝ) + r₁) + g₀ * (s₀:ℝ))

theorem extra_bound (hb : 0 ≤ b) (hW : Activity.size W ≤ exp b)
    (hgeo : ∀ v : ↥(V₀), (changed v:ℝ) + (T v).card + r₁ ≤ r₀ + t * (s₀:ℝ)) (v : ↥(V₀)) :
    extra changed b r₁ g₀ v * Activity.size W ^ (T v).card ≤
      exp (b * r₀ + (b*t+g₀) * (s₀:ℝ)) := by
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) hW _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_mul_natCast,← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (hgeo v) hb]

theorem within (hb : 0 ≤ b) (hW : Activity.size W ≤ exp b)
    (hgeo : ∀ v : ↥(V₀), (changed v:ℝ) + (T v).card + r₁ ≤ r₀ + t * (s₀:ℝ))
    (hk : b*t+g₀ ≤ k) (hc : Covered (A := A) (M := M) hp d pad P K w k J Z I) :
    (∑ v, ∑ y, ∑ c, ∑ a, bill s hp d W pad P K w h z
      (extra changed b r₁ g₀) v y c a) ≤ exp (b * r₀) := by
  refine (paid s hp d W pad P K w h z (extra changed b r₁ g₀)
    (Real.exp_pos _).le (fun _ => (Real.exp_pos _).le)
    (extra_bound W changed hb hW hgeo) hc).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) (s₀))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune
end
