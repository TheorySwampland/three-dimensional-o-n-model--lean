module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Decompose.Split
import Mathlib.Algebra.BigOperators.Module

/-! Recover the unmarked partition by paying the price once on each side of the split. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Finset Reference
open Precision.Count (Connected)
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos)
open Acceleration.Register (Packet support size span region Geometry lattice mem_support subset_support)
open Translation.Vacuum (blocks touch distant)
open scoped Classical

variable {X Y Z M : Finset Site} {x y z : Site} {H r u δ : ℝ} {m k n : ℕ}
    {D E S T P V W : Finset (Finset Site)} {p q a b : Marked} {C C' : Finset Marked}

open Translation.Packet (packets mem_packets)
open Translation.Vacuum (edges hits)
open Shield.Frontier.Letter (Attached)
open Joining.Precision.Partition (free free_disjoint free_contains exists_component)


variable {G : Type*} [AddCommMonoid G] [Module ℝ G]

theorem split_sum (g : Geometry m H r u δ) (hd : D ⊆ S)
    (he : Available m H S D M) (f : Finset (Finset Site) → G) :
    (∑ W ∈ packets H D, f W) = ∑ v ∈ splits m H S D M,
      price v.1.1 • price v.2.1 • f (v.1.1 ∪ v.2.1) := by
  rw [← total]
  symm
  refine sum_bij (fun v _ => fuse v) (fun v h => (mem_splits.mp h).fused g he)
    (fun v hv w hw e => (mem_splits.mp hv).unique (mem_splits.mp hw) g e) ?_ ?_
  · intro p hp
    obtain ⟨v,hv,h⟩ := exists_split hd hp m M
    exact ⟨v,hv,h⟩
  intro v hv
  change _ = price (v.1.1 ∪ v.2.1) • f (v.1.1 ∪ v.2.1)
  rw [price_union ((mem_splits.mp hv).disjoint g),mul_smul]

theorem marked (g : Geometry m H r u δ) (hp : Includes m H S P)
    (hd : D ⊆ S) (he : Available m H S D M) (f : Finset (Finset Site) → G) :
    (∑ W ∈ packets H D, f W) = ∑ v ∈ attached m H S M, if v.1 ∈ packets H D then
      price v.1 • ∑ T ∈ (blocks (lattice H)).families (distant (lattice H) P (M ∪ output m v.2)),
        ∑ c : Choice m H S T, cost c • f (v.1 ∪ assemble c) else 0 := by
  rw [split_sum g hd he,splits,sum_sigma,← sum_filter]
  refine sum_congr rfl fun v _ => ?_
  rw [← exterior g hp _ (fun W => f (v.1 ∪ W)),smul_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
