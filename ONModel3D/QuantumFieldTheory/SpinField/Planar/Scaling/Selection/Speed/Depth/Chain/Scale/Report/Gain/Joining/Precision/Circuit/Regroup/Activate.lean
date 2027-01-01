module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Regroup.Factors

/-! Each transmitted row receives its own signed kernel. The retained row receives every corrected channel on protected parents, including those without an activity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Regroup

open Finset Acceleration Turn
open Register (Geometry Packet lattice contact_iff)
open Draw (Marked Mark output Choice markedPackets mem_markedPackets Agrees Includes Available
  attached splits mem_splits fuse exteriorSet combined ensemble outside)
open Translation.Packet (packets packets_eq mem_packets)
open Translation.Vacuum (blocks distant)
open Stress.Fixed.Construction.Mesh.Root
open Precision.Count (Connected)
open Lift (marker)
open scoped Classical

variable {H r u δ : ℝ} {m : ℕ} {M A U B X Y : Finset Site}
    {S D P T V W : Finset (Finset Site)} {p q : Marked}

variable {G : Type} [AddCommMonoid G] [Module ℝ G]
    (K L : Site → ℝ) (f : Finset (Finset Site) → G)

local notation "S₀" => labels H U
local notation "D₀" => distant (lattice H) (labels H U) B
local notation "P₀" => labels H A

def activatedSum (A M : Finset Site) (p : Marked) (c : Choice m H S T) :=
  ∑ v : ↥(options m (A \ M) p), ∑ w : Far m (A \ M) c,
    factors p c K L v w • f (together p c v w)

theorem support_inside (ht : T ∈ packets H (outside m H (labels H A) M p)) : Register.support T ⊆ A := by
  intro y hy
  obtain ⟨Y,hY,hy⟩ := Register.mem_support.mp hy
  exact (mem_labels.mp (mem_filter.mp ((mem_packets.mp ht).1 hY)).1).1 hy

theorem activate (g : Geometry m H r u δ)
    (h : ∀ x, x ∈ U ↔ Block.index 0 m x ∈ A)
    (hB : B.image (Block.index 0 m) ⊆ M) (hM : M ⊆ A) :
    (∑ V ∈ packets H D₀, (∏ y ∈ A, K y) • f V) =
    ∑ p ∈ attached m H S₀ M, if p.1 ∈ packets H D₀ then Draw.price p.1 •
      ∑ T ∈ packets H (outside m H P₀ M p), ∑ c : Choice m H S₀ T,
        Draw.cost c • activatedSum K L f A M p c else 0 := by
  rw [expansion K L f g h hB]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p.1 ∈ packets H D₀
  · rw [ite_eq_left hp,ite_eq_left hp]
    refine congrArg (Draw.price p.1 • ·) (sum_congr rfl fun T ht =>
      sum_congr rfl fun c _ => congrArg (Draw.cost c • ·) ?_)
    obtain ⟨hs,hp⟩ := mem_packets.mp hp
    have ho := occupancy h (hs.trans (filter_subset _ _))
    change (∑ V ∈ options m (A \ M) (gather p c), packet K L f A M m (gather p c) V) = _
    rw [separate p c g hp ht,activatedSum]
    refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
    exact congrArg (· • f (together p c v w))
      (factor p c g hp ht K L hM ho (support_inside ht) v w)
  simp only [ite_eq_right hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Regroup
end
