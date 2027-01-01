module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Decompose.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Exterior

/-! An exterior condition excludes entire output supports but retains the full mark weights on the others. -/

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


def exteriorSet (m : ℕ) (H : ℝ) (S : Finset (Finset Site)) (M : Finset Site) :=
  (markedPackets H S).filter fun p => (lattice H).Apart (output m p.2) M

theorem mem_exteriorSet : p ∈ exteriorSet m H S M ↔
    (p.1 ⊆ S ∧ Packet H p.1) ∧ (lattice H).Apart (output m p.2) M := by
  rw [exteriorSet,mem_filter,mem_markedPackets]

theorem distant_iff (hs : T ⊆ P) :
    T ⊆ distant (lattice H) P M ↔ (lattice H).Apart (support T) M := by
  constructor
  · intro h x hx
    obtain ⟨X,hX,hx⟩ := mem_support.mp hx
    exact (mem_filter.mp (h hX)).2 x hx
  intro h X hX
  exact mem_filter.mpr ⟨hs hX,h.restrict (subset_support hX) Subset.rfl⟩

theorem outside_iff (ht : T ∈ (blocks (lattice H)).families P) :
    T ∈ (blocks (lattice H)).families (distant (lattice H) P M) ↔
      (lattice H).Apart (support T) M := by
  obtain ⟨hs,ha⟩ := (blocks _).mem_families.mp ht
  rw [(blocks _).mem_families,distant_iff hs,and_iff_left ha]

variable {G : Type*} [AddCommMonoid G] [Module ℝ G]

theorem exterior (g : Geometry m H r u δ) (hp : Includes m H S P) (M : Finset Site)
    (f : Finset (Finset Site) → G) :
    (∑ p ∈ exteriorSet m H S M, price p.1 • f p.1) =
      ∑ T ∈ (blocks (lattice H)).families (distant (lattice H) P M),
        ∑ c : Choice m H S T, cost c • f (assemble c) := by
  let F (p : Marked) := if (lattice H).Apart (output m p.2) M then f p.1 else 0
  have he : (blocks (lattice H)).families (distant (lattice H) P M) =
      ((blocks (lattice H)).families P).filter fun T => (lattice H).Apart (support T) M := by
    ext T
    rw [mem_filter]
    constructor
    · intro h
      obtain ⟨hs,ha⟩ := (blocks _).mem_families.mp h
      have ht := (blocks _).mem_families.mpr ⟨hs.trans (filter_subset _ _),ha⟩
      exact ⟨ht,(outside_iff ht).mp h⟩
    exact fun h => (outside_iff h.1).mpr h.2
  have hs : (∑ p ∈ exteriorSet m H S M, price p.1 • f p.1) =
      ∑ p ∈ markedPackets H S, price p.1 • F p := by
    rw [exteriorSet,sum_filter]
    exact sum_congr rfl fun p _ => by unfold F; split <;> simp
  rw [hs,regroup g hp,he,sum_filter]
  refine sum_congr rfl fun T hT => ?_
  have ht := ((blocks _).mem_families.mp hT).2
  by_cases hx : (lattice H).Apart (support T) M
  · rw [ite_eq_left hx]
    refine sum_congr rfl fun c _ => ?_
    unfold F
    rw [partition_output c g ht,ite_eq_left hx]
    rfl
  rw [ite_eq_right hx]
  refine sum_eq_zero fun c _ => ?_
  unfold F
  rw [partition_output c g ht,ite_eq_right hx,smul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
