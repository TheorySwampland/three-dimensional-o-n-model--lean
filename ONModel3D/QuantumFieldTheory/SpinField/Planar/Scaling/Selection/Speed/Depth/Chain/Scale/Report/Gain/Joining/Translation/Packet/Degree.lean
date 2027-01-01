module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Bill

/-! The cardinality of the assigned parents never exceeds the number of contributing children, even for a marked transition. -/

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



variable {t : ℂ} {f g : Reading} {w : Finset Site → ℂ}

theorem assemble_output (c : Choice m H S T) : output m (assemble c) = support T := by
  ext x
  rw [mem_output,mem_support]
  constructor
  · rintro ⟨X,hX,hx⟩
    obtain ⟨Y,hY⟩ := mem_assemble.mp hX
    exact ⟨Y.val,Y.property,(output_choice c Y) ▸ subset_output m hY hx⟩
  rintro ⟨Y,hY,hx⟩
  have hu : x ∈ output m (c ⟨Y,hY⟩).val := by rw [output_choice]; exact hx
  obtain ⟨X,hX,hx⟩ := mem_output.mp hu
  exact ⟨X,mem_assemble.mpr ⟨⟨Y,hY⟩,hX⟩,hx⟩

theorem choice_size (hs : ∀ X ∈ S, Connected H X) (ht : Acceleration.Register.Packet H T)
    (c : Choice m H S T) : size T ≤ size (assemble c) := by
  rw [← ht.support_card,← assemble_output c]
  exact card_biUnion_le.trans (sum_le_sum fun X hX => title_size (hs X (within c hX)).1 m)

theorem disjoint_choice (hv : Acceleration.Register.Packet H V)
    (ht : T ⊆ distant (lattice H) P (M ∪ output m V)) (c : Choice m H S T) :
    Disjoint V (assemble c) := by
  refine disjoint_left.mpr fun X hx hx' => ?_
  obtain ⟨y,hy⟩ := title_nonempty m (hv.connected X hx).1
  have he := subset_output m hx' hy
  rw [assemble_output] at he
  obtain ⟨Y,hY,h⟩ := mem_support.mp he
  exact (mem_filter.mp (ht hY)).2 y h y (mem_union_right _ (subset_output m hx hy)) (.inl rfl)

theorem choice_degree (hs : ∀ X ∈ S, Connected H X) (hv : Acceleration.Register.Packet H V)
    (ht : T ∈ packets H (distant (lattice H) P (M ∪ output m V))) (c : Choice m H S T) :
    size V + size T ≤ size (V ∪ assemble c) := by
  have hd := disjoint_choice hv (mem_packets.mp ht).1 c
  have he : size (V ∪ assemble c) = size V + size (assemble c) := by
    unfold size
    rw [sum_union hd]
  rw [he]
  exact Nat.add_le_add_left (choice_size hs (mem_packets.mp ht).2 c) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
