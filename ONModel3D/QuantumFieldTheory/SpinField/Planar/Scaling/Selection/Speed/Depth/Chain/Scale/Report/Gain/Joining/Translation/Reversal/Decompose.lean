module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Cancel

/-! A region has a unique decomposition into separated connected supports. It is independent of the enclosing trial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology

variable {K E : Type} [_root_.Field K] [AddCommGroup E] [Module K E]
    {t : K} {a : Finset Site → K} {f : Finset Site → E} {X Y U : Finset Site}

open Vacuum (pieces available distant)
open Translation.Packet (packets mem_packets)
variable {H : ℝ} {D S P : Finset (Finset Site)} {b : Finset (Finset Site) → E}

def split (H : ℝ) (X : Finset Site) := (Vacuum.decompose (lattice H) X).choose

theorem split_valid (H : ℝ) (X : Finset Site) :
    Vacuum.Pack (lattice H) X (split H X) ∧ cover (split H X) = X :=
  (Vacuum.decompose (lattice H) X).choose_spec

theorem split_packet (hH : 0 ≤ H) (X : Finset Site) :
    Acceleration.Register.Packet H (split H X) := by
  have hp := (split_valid H X).1
  exact ⟨fun Y hY => Packet.piece_connected hH (((blocks _).mem_families.mp hp).1 hY),
    fun Y hY Z hZ hn => (apart_iff hH).mp (hp.apart hY hZ hn)⟩

theorem support_split (H : ℝ) (X : Finset Site) : support (split H X) = X := by
  refine Eq.trans ?_ (split_valid H X).2
  ext
  simp [support,cover]

theorem split_support (h : Acceleration.Register.Packet H D) : split H (support D) = D := by
  have he := split_valid H (support D)
  have hh : cover (split H (support D)) = cover D := by
    rw [he.2]
    ext
    simp [support,cover]
  exact Subset.antisymm (he.1.included h.pack hh) (h.pack.included he.1 hh.symm)

theorem split_empty (hH : 0 ≤ H) : split H ∅ = ∅ := by
  have h := split_packet hH ∅
  have hu := h.support_card
  rw [support_split,card_empty] at hu
  refine eq_empty_of_forall_notMem fun Y hy => ?_
  have he := card_pos.mpr (h.connected _ hy).1
  have hh : Y.card ≤ size (split H ∅) :=
    single_le_sum (f := fun Z => Z.card) (fun _ _ => Nat.zero_le _) hy
  omega

def table (H : ℝ) (b : Finset (Finset Site) → E) (X : Finset Site) := b (split H X)

def restore (t : K) (b : Finset (Finset Site) → E) (D : Finset (Finset Site)) :=
  t^(size D) • b D

theorem aggregate (hH : 0 ≤ H) (t : K) (U : Finset Site) (b : Finset (Finset Site) → E) :
    ∑ D ∈ packets H (pieces (lattice H) U), restore t b D = evaluate t (table H b) U := by
  rw [evaluate,← Packet.opening hH]
  refine sum_congr rfl fun D hD => ?_
  have hd := (mem_packets.mp hD).2
  rw [table,split_support hd,hd.support_card,restore]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
