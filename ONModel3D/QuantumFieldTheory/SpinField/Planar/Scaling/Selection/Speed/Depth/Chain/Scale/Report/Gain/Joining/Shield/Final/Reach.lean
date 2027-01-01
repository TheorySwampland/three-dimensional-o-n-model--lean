module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Scale

/-! The support of every child choice stays inside the parent region and avoids the earlier observation and the new marked packet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final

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

open Acceleration.Register (Geometry output title_singleton mem_output)
open Stress.Fixed.Construction.Mesh.Root.Block (index)
open Translation.Packet (packets mem_packets labels remaining seedRegister outside)
open Translation.Vacuum (pieces distant)

variable {m : ℕ} {r u δ : ℝ} {Z M W : Finset Site} {T S : Finset (Finset Site)}

open Translation.Reversal (child)
open Translation.Packet (Choice assemble within assembled assemble_output disjoint_choice)

variable {l : Finset Site → E} {o : Finset Site → F} {z b : Reading}
    (J : E →ₗ[ℂ] F →ₗ[ℂ] ℂ)

theorem avoids (h : T ⊆ distant (lattice H) P M) (c : Choice m H S T) :
    (lattice H).Apart (output m (assemble c)) M := by
  rw [assemble_output]
  intro x hx
  obtain ⟨X,hX,hx⟩ := mem_support.mp hx
  exact (mem_filter.mp (h hX)).2 x hx

theorem separation (g : Geometry m H r u δ)
    (hv : V ∈ packets H (pieces (lattice H) Z))
    (ht : T ∈ packets H (distant (lattice H) P (M.image (index 0 m) ∪ output m V)))
    (c : Choice m H (pieces (lattice H) Z) T) :
    (lattice H).Apart (support V) (support (assemble c)) ∧
    support V ∪ support (assemble c) ⊆ Z ∧
    ∀ Q ⊆ support (assemble c), Translation.Reversal.split H Q ⊆ outside H Z M := by
  have h := avoids (mem_packets.mp ht).1 c
  have hc := assembled g (mem_packets.mp ht).2 c
  have hu := split_inside (within c)
  refine ⟨split_apart g (mem_packets.mp hv).2 hc
    (h.restrict Subset.rfl subset_union_right).flip,
    union_subset (split_inside (mem_packets.mp hv).1) hu,fun Q hq => ?_⟩
  exact kept g.positive.le (hq.trans hu)
    ((remote g hc (h.restrict Subset.rfl subset_union_left)).restrict hq Subset.rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final
end
