module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Room

/-! Charge a packet once through its number of occupied child cells. The terminal map sees the original history and the remaining derivative order. -/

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

def Match (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (j : ℕ) (M : Finset Site)
    (D : Finset (Finset Site)) (n a ℓ e h : ℕ) (b c : ℝ) (f g : Leaf) :=
  ∀ L : History, L.length = n → accepted m H U j M D L → volume L ≤ a →
    Early ℓ e h b c (jet (f L) (a - volume L)) (jet (g L) (a - volume L))

theorem Match.tail (ht : Match m H U j M D (n+1) a ℓ e h b c f g)
    (hv : V ∈ active m H (labels H U j) D M a) :
    Match m H U (j+1) (nextMark m M V) (remainder m H U j M V) n (a - size V) ℓ e h b c
      (push f V) (push g V) := by
  rw [active_eq,mem_filter] at hv
  intro L hl ha he
  have hu := ht (V :: L) (by rw [List.length_cons,hl]) (by rw [accepted]; exact ⟨hv.1,ha⟩)
    (by rw [volume]; omega)
  rw [volume,← Nat.sub_sub] at hu
  exact hu

theorem next_limit (h : V ∈ active m H S D M a) (hp : M.card + a ≤ p) :
    (nextMark m M V).card + (a - size V) ≤ p := by
  have hh := next_count (active_packet h) m M
  have hs := (mem_active.mp h).2.2
  omega

theorem active_bound (hk : a ≤ k) (hp : M.card + a ≤ p) (hH : 0 ≤ H)
    (hh : options m H p k ≤ h) : (active m H S D M a).card ≤ h :=
  (card_le_card (active_mono hk)).trans
    ((count_active hH (by omega : M.card ≤ p)).trans hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
