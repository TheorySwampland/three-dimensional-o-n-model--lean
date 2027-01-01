module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Fair.History

/-! Index each frozen activity by its own level and support. Sites reused at distinct levels are charged separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Fair

open Finset
open scoped Classical

open Translation.Reversal (divide recover recurrence Regular marginal convolution pressure diagonal)

variable {E F G : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup G] [Module ℂ G]
    {t : ℂ} {a : Finset Site → ℂ}
    {X Y A B : Finset Site}

open Acceleration.Register (support lattice size mem_support apart_iff)
open Translation.Reversal (gas split_packet split_support support_split table normalizedPacket)
open Translation.Packet (Reading)

variable {D V P : Finset (Finset Site)} {H : ℝ}

open Acceleration.Register (Geometry)
open Stress.Fixed.Construction.Mesh.Root.Block (index)
open Translation.Packet (packets mem_packets labels remaining seedRegister outside)
open Translation.Vacuum (pieces distant)

variable {m : ℕ} {r u δ : ℝ} {Z M W : Finset Site} {T S : Finset (Finset Site)}

open Turn.Draw (Marked Mark Choice assemble output title_singleton mem_output)
variable {v : Marked} {z b : Reading}

open Translation.Reversal.Average (rise branches)
open Translation.Reversal (raw feeAt)

variable {U : ℕ → Finset Site} {j N : ℕ} {C K y₀ y : ℝ} {M₀ : Finset Site} {b₀ : Reading}

abbrev SlotIndex := ℕ × Finset Site

def append (L : Finset SlotIndex) (j : ℕ) (T : Finset (Finset Site)) :=
  L ∪ T.image (Prod.mk (j+1))

def Valid (H : ℝ) (U : ℕ → Finset Site) (j : ℕ) (L : Finset SlotIndex) :=
  ∀ i ∈ L, i.1 ≤ j ∧ i.2 ∈ labels H U i.1

def payment (C K : ℝ) (L : Finset SlotIndex) :=
  ∏ i ∈ L, ‖feeAt C K i.1 i.2‖

variable {L : Finset SlotIndex}

theorem Valid.next (h : Valid H U j L) (ht : T ⊆ labels H U (j+1)) :
    Valid H U (j+1) (append L j T) := by
  intro i hi
  rcases mem_union.mp hi with hi|hi
  · exact ⟨Nat.le_succ_of_le (h i hi).1,(h i hi).2⟩
  obtain ⟨X,hX,rfl⟩ := mem_image.mp hi
  exact ⟨le_rfl,ht hX⟩

theorem Valid.payment_eq (h : Valid H U j L) (C K : ℝ) (T : Finset (Finset Site)) :
    payment C K (append L j T) =
      payment C K L * ∏ X ∈ T, ‖feeAt C K (j+1) X‖ := by
  have hd : Disjoint L (T.image (Prod.mk (j+1))) := by
    refine disjoint_left.mpr fun i hi he => ?_
    obtain ⟨X,_,rfl⟩ := mem_image.mp he
    exact (Nat.not_succ_le_self j) (h _ hi).1
  have hin : Function.Injective (Prod.mk (j+1) : Finset Site → SlotIndex) :=
    fun _ _ he => congrArg Prod.snd he
  rw [payment,append,prod_union hd,prod_image hin.injOn]
  rfl

inductive Stored (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (t : ℂ)
    (z : Reading) (M₀ : Finset Site) (b₀ : Reading) :
    ℕ → Finset Site → Reading → Finset SlotIndex → Prop
  | start : Stored m H U t z M₀ b₀ 0 M₀ b₀ ∅
  | step {j : ℕ} {M : Finset Site} {b : Reading} {L : Finset SlotIndex} {v : Marked} {A : Finset Site} (h : Stored m H U t z M₀ b₀ j M b L)
      (hv : v ∈ branches m H (labels H U (j+1)) (M.image (index 0 m)))
      (ha : A ∈ selection H v.1 (outside H (U (j+1)) M)) :
      Stored m H U t z M₀ b₀ (j+1) (M.image (index 0 m) ∪ output m v.2)
        (ordinary m H (U (j+1)) t (rise m H U z t j) b A)
        (append L j (Translation.Reversal.split H A))

theorem Stored.valid (h : Stored m H U t z M₀ b₀ j M b L) : Valid H U j L := by
  induction h with
  | start => exact fun _ h => (notMem_empty _ h).elim
  | step _ _ ha ih =>
    exact ih.next ((mem_filter.mp ha).2.trans (Translation.Packet.outside_subset ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Fair
end
