module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Fair.Ledger
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Fair.Transfer

/-! At each scale compare with the full physical table, keeping the selected positions in the test while taking the exterior quotient. -/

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
open Translation.Packet (restore)

variable {L : Finset SlotIndex}

def degree (L : Finset SlotIndex) := ∑ i ∈ L, i.2.card

theorem Valid.degree_append (h : Valid H U j L) (T : Finset (Finset Site)) :
    degree (append L j T) = degree L + size T := by
  have hd : Disjoint L (T.image (Prod.mk (j+1))) := by
    refine disjoint_left.mpr fun i hi he => ?_
    obtain ⟨X,_,rfl⟩ := mem_image.mp he
    exact (Nat.not_succ_le_self j) (h _ hi).1
  have hin : Function.Injective (Prod.mk (j+1) : Finset Site → SlotIndex) :=
    fun _ _ he => congrArg Prod.snd he
  rw [degree,append,sum_union hd,sum_image hin.injOn]
  rfl

def Matches (H : ℝ) (U : ℕ → Finset Site) (t : ℂ) (J : Finset SlotIndex → ℂ)
    (j : ℕ) (M : Finset Site) (L : Finset SlotIndex) (b : Reading) : Prop :=
  ∀ T ∈ packets H (outside H (U (j+1)) M), J (append L j T) = t^degree L * t^size T * b T

def Moves (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (t : ℂ) (z : Reading)
    (J : Finset SlotIndex → ℂ) (j : ℕ) (L : Finset SlotIndex)
    (A M : Finset Site) : Prop :=
  ∀ T ∈ packets H (outside H (U (j+2)) M),
    J (append (append L j (Translation.Reversal.split H A)) (j+1) T) =
      physical m H (labels H U (j+1)) (restore t (rise m H U z t j))
        (fun Y => J (append L j (Translation.Reversal.split H (A ∪ Y)))) T

variable {J : Finset SlotIndex → ℂ}

theorem Matches.next (g : Geometry m H r u δ) (h : Matches H U t J j M L b)
    (hl : Valid H U j L)
    (hv : v ∈ branches m H (labels H U (j+1)) (M.image (index 0 m)))
    (ha : A ∈ selection H v.1 (outside H (U (j+1)) M))
    (hm : Moves m H U t z J j L A (M.image (index 0 m) ∪ output m v.2)) :
    Matches H U t J (j+1) (M.image (index 0 m) ∪ output m v.2)
      (append L j (Translation.Reversal.split H A))
      (ordinary m H (U (j+1)) t (rise m H U z t j) b A) := by
  intro T hT
  rw [hm T hT,ordinary]
  apply restore_lift g (mem_packets.mp hT).2
  intro c Y hy
  obtain ⟨hs,_,hk⟩ := separation (P := labels H U (j+2)) (M := M) (Z := U (j+1))
    (v := v) g (branch_packet hv) hT c
  obtain ⟨ha',ha''⟩ := mem_filter.mp ha
  have hd := hs.restrict (mem_powerset.mp ha') hy
  have hu : Translation.Reversal.split H (A ∪ Y) ⊆ outside H (U (j+1)) M := by
    rw [split_union g.positive.le hd]
    exact union_subset ha'' (hk _ hy)
  have hsize (W : Finset Site) : size (Translation.Reversal.split H W) = W.card := by
    rw [← (split_packet g.positive.le W).support_card,support_split]
  rw [h _ (mem_packets.mpr ⟨hu,split_packet g.positive.le _⟩),hl.degree_append,hsize,hsize,
    card_union_of_disjoint (disjoint hd),pow_add,pow_add]
  simp only [table,support_split,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Fair
end
