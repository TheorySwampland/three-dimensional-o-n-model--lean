module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Guard
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Geometric losses at fixed order are absorbed later by choosing the compared prefix short enough. -/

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

variable {S' : Finset (Finset Site)} {y : Site}

variable {b b' : ℂ → Reading} {a i : ℕ} {E : ℝ}

def loss (m : ℕ) (H : ℝ) (p k : ℕ) : ℝ := options m H p k * (multiplicity m k:ℝ)

theorem loss_one (m : ℕ) (H : ℝ) (p k : ℕ) : 1 ≤ loss m H p k := by
  unfold loss options multiplicity
  exact one_le_mul_of_one_le_of_one_le
    (by simp only [Nat.cast_pow,Nat.cast_ofNat]; exact one_le_pow₀ one_le_two)
    (by simp only [Nat.cast_pow,Nat.cast_ofNat]; exact one_le_pow₀ one_le_two)

set_option maxHeartbeats 800000 in
theorem Close.series_error (h : Close m H N j a D b b' E)
    (g : Geometry m H r u δ) (he : 0 ≤ E)
    (h₁ : Guard m H N k B U j n) (h₂ : Guard m H N k B U' j n)
    (hs : Shared m H k (labels H U j) (labels H U' j) M D D')
    (hm : inside M B) (ha : a ≤ k) (hp : M.card+a ≤ p)
    (hD : Reachable m H U j M D)
    (hb : RegularTable b 0) (hb' : RegularTable b' 0) :
    |jet (series m H U j M D (walk m H U j b) n) a -
      jet (series m H U' j M D' (walk m H U' j b') n) a| ≤ loss m H p k ^ n * E := by
  induction n generalizing j M D D' a b b' E with
  | zero =>
    rw [pow_zero,one_mul,series,series,walk,walk]
    exact h ∅ (empty_packet H D) (by simp [inside,support]) a (by simp [size])
  | succ n ih =>
    have eq := hs.eq g.positive.le ha
    rw [walk_order hb,walk_order hb',← eq]
    have hj : j < N/2 := by have := h₁.2.1; have := h₁.2.2.1; omega
    have hw : loss m H p k ^ (n+1)*E = (options m H p k:ℝ) *
        (loss m H p k ^ n * (multiplicity m k * E)) := by unfold loss; ring
    rw [hw]
    refine sum_error _ (by unfold loss; positivity) (active_bound ha hp g.positive.le le_rfl)
      (fun V hv => ?_)
    have hn := next_inside g h₁.1.large hm (active_mono ha hv)
    have hc := h.next g hj he (h₁.2.2.2 j le_rfl (by omega)).1
      (h₂.2.2.2 j le_rfl (by omega)).1 hD hv (h₁.support g.positive.le hm hv ha) hb hb' ha
    exact ih hc (by positivity) h₁.tail h₂.tail (common_next h₁.1 h₂.1 hn)
      hn (by omega) (next_limit hv hp) (next_reachable g U j M V) hb.pass hb'.pass

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
