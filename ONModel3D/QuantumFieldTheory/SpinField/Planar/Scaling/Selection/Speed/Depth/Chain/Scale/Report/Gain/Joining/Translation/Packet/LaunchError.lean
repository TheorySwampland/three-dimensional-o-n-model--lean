module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.PrefixWalk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Paired
import Mathlib.Tactic.Positivity

/-! Bound the whole retained coefficient after matching the initial supports and then summing only active histories. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


variable {m : ℕ} {H r u δ : ℝ} {S P D T₀ : Finset (Finset Site)}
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
open Attach (Launch)
variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A]
    {T T' : Tilt A} {s : ℝ} {F : Test A} {x : Launch T F s b c ℓ a} {y : Launch T' F s b c ℓ a}
    {R : Register Site} {W : Finset Site} {φ ψ : Finset Site → Leaf}

variable {N i : ℕ} {E : ℝ}

set_option maxHeartbeats 800000 in
theorem launch_error
    (h₁ : Prefix m H U (seedRegister m M) n k x (walks m H U T F))
    (h₂ : Prefix m H U' (seedRegister m M) n k y (walks m H U' T' F))
    (g : Geometry m H r u δ) (hs : 0 < s) (hi : i ≤ k)
    (hp : M.card ≤ p) (hm : inside M B) (hB : (k+1:ℝ)*H ≤ B)
    (hU : Guard m H N k B U 1 n) (hU' : Guard m H N k B U' 1 n)
    (hT : contains (U 1) (width m*B + radius m H k))
    (hT' : contains (U' 1) (width m*B + radius m H k))
    (hf : Smooth T 0) (hf' : Smooth T' 0)
    (he : 0 ≤ E) (h : StartClose m H N k M T T' F E)
    {L : ℕ} (hL : ∀ j ≤ k,
      ((Attach.starts (grid T.zone h₁.positive) (seedRegister m M) T.zone).filter
        (fun V => V.card ≤ j)).card ≤ L) :
    |jet x.keepValue i - jet y.keepValue i| ≤ L * (loss m H (p+k) k ^ n * E) := by
  rw [h₁.beginAt] at hT
  rw [h₂.beginAt] at hT'
  have hR : inside ((seedRegister m M).current 0) B := by rwa [seed_current]
  have hx := chart g h₁.initial h₂.initial (h₂.roots.trans h₁.roots.symm)
    (by rw [h₁.roots]; exact hR) hB hT'
  have hy := chart g h₂.initial h₁.initial (h₁.roots.trans h₂.roots.symm)
    (by rw [h₂.roots]; exact hR) hB hT
  have hbase : x.terms = Attach.starts (grid T.zone h₁.positive) (seedRegister m M) T.zone := by
    rw [Launch.terms,h₁.initial,Attach.starts,Attach.starts,h₁.roots]
  rw [x.order hs,y.order hs,← hx.eq hy hi]
  refine sum_error _ (by unfold loss; positivity) (by rw [Launch.active,hbase]; exact hL i hi)
    (fun W hw => ?_)
  obtain ⟨hw,hk⟩ := mem_filter.mp hw
  have hw' : W ∈ x.active k := mem_filter.mpr ⟨hw,hk.trans hi⟩
  have hroot := h₁.inside g hw' hR hB
    ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hU.1.large)
  have hl : (root m ((seedRegister m M).current 0) W).card + (i-W.card) ≤ p+k := by
    rw [seed_current,root]
    have hh := card_union_le M W
    have ht := card_image_le (s := M ∪ W) (f := Block.index 0 m)
    omega
  rw [h₁.jet_eq hw',h₂.jet_eq (hx.subset le_rfl hw')]
  rw [hbase] at hw
  exact (h h₁.positive W hw _ (by omega : i-W.card+W.card ≤ k)).series_error g he hU hU'
    (h₁.initial_shared h₂ hT hT' hroot) hroot (by omega) hl
    (first_reachable g h₁.beginAt W M) (hf.raw F W) (hf'.raw F W)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
