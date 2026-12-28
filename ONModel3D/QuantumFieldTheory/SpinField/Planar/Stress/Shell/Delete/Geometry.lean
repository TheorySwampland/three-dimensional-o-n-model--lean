module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Delete.Layers
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Separated
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-!
# Two fixed layers for weighted deletion

The first box has radius l. Cutting at four times this radius recovers
exactly the free prediction law. The outer interface at sixteen times
the radius is untouched by either of the remote deletions.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist Filter
open MeasureTheory hiding average
open scoped Topology

namespace Delete

open Joint

open Critical NonGaussian Construction Construction.WallGate
open XY.Current (internalBonds mem_internal internal_mono)

variable {Ω A B S T : Finset Site} {D E : Finset LatticeBond}
    {β C : ℝ} {o : ↥Ω}

variable {l : ℕ}

def ring (l : ℕ) := box (4 * l + 1) \ box (4 * l - 1)
def core (l : ℕ) := box (16 * l - 1)
def wall (l : ℕ) := cubeWall (16 * l)

theorem core_wall (l : ℕ) : core l ∪ wall l = box (16 * l) := by
  unfold core wall cubeWall
  ext x
  simp only [Finset.mem_union, Finset.mem_sdiff]
  have h : x ∈ box (16 * l - 1) → x ∈ box (16 * l) := fun h =>
    Cut.box_subset (Nat.sub_le _ _) h
  tauto

theorem cut_ends (hl : 1 ≤ l) : cut (box (4 * l)) ⊆ internalBonds (ring l) := by
  intro e he
  obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp he
  have ho : neighborhood (box (4 * l - 1)) ⊆ box (4 * l) :=
    (Activation.neighborhood_box _).trans (Cut.box_subset (by omega))
  have hc : e ∉ incidentBonds (box (4 * l - 1)) := by
    intro h
    exact hn (mem_internal.mpr ⟨ho (endpoints_mem h).1, ho (endpoints_mem h).2⟩)
  rw [mem_incident] at hc
  exact mem_internal.mpr
    ⟨Finset.mem_sdiff.mpr ⟨Activation.neighborhood_box _ (endpoints_mem hm).1,
      fun h => hc (Or.inl h)⟩,
     Finset.mem_sdiff.mpr ⟨Activation.neighborhood_box _ (endpoints_mem hm).2,
      fun h => hc (Or.inr h)⟩⟩

theorem core_contains (hl : 1 ≤ l) : ring l ⊆ core l :=
  Finset.sdiff_subset.trans (Cut.box_subset (by omega))

theorem outer_away : Disjoint (wall l) (core l) := Finset.sdiff_disjoint

theorem layers (hl : 1 ≤ l) (hs : Disjoint S (core l)) :
    Layers (box l) (box (4 * l)) (ring l) (core l) (wall l) S := by
  refine ⟨Cut.box_subset (by omega), Cut.box_subset (by omega), core_contains hl,
    cut_ends hl, hs, outer_away.symm, ?_, ?_⟩
  · rw [core_wall]
    exact (Activation.neighborhood_box _).trans (Cut.box_subset (by omega))
  · refine Finset.disjoint_union_right.mpr ⟨?_, ?_⟩
    · exact Finset.sdiff_disjoint.mono_right (Cut.box_subset (by omega))
    · exact (Finset.disjoint_union_right.mpr
        ⟨outer_away.symm, hs.symm⟩).mono_left (core_contains hl)

theorem ring_gap (hl : 1 ≤ l) (hs : Disjoint S (core l))
    {x y : Site} (hx : x ∈ ring l) (hy : y ∈ box l ∪ (wall l ∪ S)) :
    2 * (l : ℝ) ≤ ‖y - x‖ := by
  have hpos : (1 : ℝ) ≤ l := by exact_mod_cast hl
  obtain ⟨hx', hx''⟩ := Finset.mem_sdiff.mp hx
  rcases Finset.mem_union.mp hy with h | h
  · have hm := lt_of_not_ge (mt mem_box_norm.mpr hx'')
    rw [Nat.cast_sub (by omega)] at hm
    push_cast at hm
    have hu := norm_sub_le_norm_sub_add_norm_sub x y 0
    rw [norm_sub_rev x y, sub_zero, sub_zero] at hu
    linarith only [hm, hu, mem_box_norm.mp h, hpos]
  · have hn : y ∉ box (16*l - 1) :=
      Finset.disjoint_left.mp (Finset.disjoint_union_left.mpr ⟨outer_away, hs⟩) h
    have hm := lt_of_not_ge (mt mem_box_norm.mpr hn)
    rw [Nat.cast_sub (by omega)] at hm
    have he := mem_box_norm.mp hx'
    push_cast at hm he
    have hu := norm_sub_le_norm_sub_add_norm_sub y x 0
    rw [sub_zero, sub_zero] at hu
    linarith only [hm, hu, he, hpos]

theorem uniform_ring (ht : Current.BoundedTwist) :
    ∃ C : ℝ, ∀ {l : ℕ}, 3 ≤ l → ∀ (Ω S : Finset Site), Disjoint S (core l) →
      Angle.UniformCross Ω (ring l) (box l ∪ (wall l ∪ S)) C := by
  obtain ⟨C, _, h⟩ := Angle.uniformCross_ratio ht (by norm_num : (0 : ℝ) ≤ 3)
  refine ⟨C, fun {l} hl Ω S hs => ?_⟩
  have hl' : (3 : ℝ) ≤ l := by exact_mod_cast hl
  refine h (2 * l) (by linarith) 0 Ω _ _ (fun x hx => ?_)
    fun _ hx _ hy => ring_gap (by omega) hs hx hy
  have hb := mem_box_norm.mp (Finset.mem_sdiff.mp hx).1
  push_cast at hb
  rw [sub_zero]
  linarith

end Delete

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
