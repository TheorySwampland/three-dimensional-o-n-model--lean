module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Decompose.Factors

/-! Every allowed position mark separates the frozen descendants from the exterior. -/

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

theorem remote {a : Mark T} (g : Geometry m H r u δ)
    (ht : Acceleration.Register.Packet H T)
    (ha : (lattice H).Apart (output m a) (M.image (index 0 m))) :
    (lattice H).Apart (support T) M := by
  refine (apart_iff g.positive.le).mpr fun x hx y hy => ?_
  obtain ⟨X,hX,hx⟩ := mem_support.mp hx
  have hs : Acceleration.Register.Packet H {{y}} := by
    constructor
    · intro Y hY
      rw [mem_singleton.mp hY]
      exact Acceleration.Register.singleton_connected g.positive.le y
    intro Y hY Z hZ hn
    exact (hn ((mem_singleton.mp hY).trans (mem_singleton.mp hZ).symm)).elim
  let c := Classical.choice (Turn.Draw.possible hs)
  have ho : output m c ⊆ M.image (index 0 m) := by
    intro m' hm
    obtain ⟨Y,hY,hm⟩ := mem_output.mp hm
    rw [mem_singleton.mp hY,title_singleton m c (mem_singleton_self _),mem_singleton] at hm
    exact hm.symm ▸ mem_image_of_mem (index 0 m) hy
  exact Turn.Draw.distinct g ht hs (ha.restrict Subset.rfl ho) hX
    (mem_singleton_self _) hx (mem_singleton_self y)

theorem separation (g : Geometry m H r u δ)
    (hv : v.1 ∈ packets H (pieces (lattice H) Z))
    (ht : T ∈ packets H (distant (lattice H) P (M.image (index 0 m) ∪ output m v.2)))
    (c : Choice m H (pieces (lattice H) Z) T) :
    (lattice H).Apart (support v.1) (support (assemble c)) ∧
    support v.1 ∪ support (assemble c) ⊆ Z ∧
    ∀ Q ⊆ support (assemble c), Translation.Reversal.split H Q ⊆ outside H Z M := by
  have hm (Y : ↥T) := (mem_filter.mp ((mem_packets.mp ht).1 Y.property)).2
  have hy (Y : ↥T) := (Turn.Draw.mem_choices.mp (c Y).property).2.1.1
  have hu := split_inside (Turn.Draw.within c)
  refine ⟨?_,union_subset (split_inside (mem_packets.mp hv).1) hu,fun Q hq => ?_⟩
  · refine (apart_iff g.positive.le).mpr fun x hx y hy' => ?_
    obtain ⟨X,hX,hx⟩ := mem_support.mp hx
    obtain ⟨R,hR,hy'⟩ := mem_support.mp hy'
    obtain ⟨Y,hR⟩ := Turn.Draw.mem_assemble.mp hR
    have ha := ((hm Y).restrict Subset.rfl subset_union_right).flip
    rw [← Turn.Draw.output_choice c Y] at ha
    exact Turn.Draw.distinct g (mem_packets.mp hv).2 (hy Y) ha hX hR hx hy'
  refine kept g.positive.le (hq.trans hu) fun x hx => ?_
  obtain ⟨R,hR,hx⟩ := mem_support.mp (hq hx)
  obtain ⟨Y,hR⟩ := Turn.Draw.mem_assemble.mp hR
  have ha := (hm Y).restrict Subset.rfl subset_union_left
  rw [← Turn.Draw.output_choice c Y] at ha
  exact remote g (hy Y) ha x (mem_support.mpr ⟨R,hR,hx⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Fair
end
