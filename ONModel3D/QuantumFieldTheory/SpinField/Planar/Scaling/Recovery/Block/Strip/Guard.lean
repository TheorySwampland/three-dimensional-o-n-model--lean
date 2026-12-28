module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Strip.Face
import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Cell

/-! A common record for translated collars. Within a guard of width
three times the subdivision length the only change is the advancing
prefix. Outside this guard, translated records may be arbitrary. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Strip.Face

open StatisticalMechanics
open Stress.Fixed.Construction.Displacement.Report.Layer
open Ramp (mem_rect)

variable (d : Face) {x c : Site} {a n p : ℕ}

theorem padding (ha : a ≤ n) (hx : d.offset a + x ∈ d.guard (3*n)) :
    x ∈ d.guard (4*n) := by
  rw [mem_guard,height_add,row_add] at hx
  exact d.mem_guard.mpr ⟨by omega,by omega,d.row_mono (by omega) hx.2.2⟩

theorem shelter (hp : p ≤ n) (hc : c ∈ d.slab p) :
    move c (box (2*n)) ⊆ d.guard (3*n) := by
  intro x hx
  have hm := LayerBridge.Patch.mem_cell.mp
    (show x ∈ LayerBridge.Patch.cell (2*n) c from hx)
  obtain ⟨hl,hu,hr⟩ := d.mem_slab.mp hc
  have ht := hm d.axis
  refine d.mem_guard.mpr ⟨?_,?_,fun i hi => ?_⟩
  · cases he : d.pos <;> simp [height,he] at hl hu ⊢ <;> omega
  · cases he : d.pos <;> simp [height,he] at hl hu ⊢ <;> omega
  · have hs := hr i hi
    have hx' := hm i
    omega

def core (n : ℕ) (out : Bool) :=
  if out then d.guard (3*n) \ d.slab (3*n) else rect (d.limits (-↑(3*n:ℕ)) 0 0)

def Local (n : ℕ) (out : Bool) (U : Finset Site) : Prop :=
  ∀ x ∈ d.guard (4*n), x ∈ U ↔
    (d.row 0 x ∧ d.height x ≤ 0) ∨ (out = true ∧ ¬ d.row 0 x)


theorem core_shape (n : ℕ) (out : Bool) :
    ∃ K : Finset (Site × Site), K.card ≤ 6 ∧ K.biUnion rect = d.core n out := by
  cases out
  · exact ⟨{d.limits (-↑(3*n:ℕ)) 0 0},by simp,by simp [core]⟩
  exact ⟨_,pieces_card (d.limits (-↑(3*n:ℕ)) (3*n:ℕ) (3*n)) (d.limits 1 (3*n:ℕ) 0),
    pieces_union ..⟩

theorem core_subset (n : ℕ) (out : Bool) :
    d.core n out ⊆ d.guard (3*n) := by
  cases out
  · intro x hx
    have hu : x ∈ rect (d.limits (-↑(3*n:ℕ)) 0 0) := hx
    obtain ⟨hl,hh,hr⟩ := d.mem_limits.mp hu
    exact d.mem_guard.mpr ⟨hl,by omega,d.row_mono (Nat.zero_le _) hr⟩
  exact Finset.sdiff_subset

theorem core_on (out : Bool) (hx : x ∈ d.guard (3*n)) :
    x ∈ d.core n out ↔ (d.row 0 x ∧ d.height x ≤ 0) ∨ (out = true ∧ ¬ d.row 0 x) := by
  have hu := d.mem_guard.mp hx
  cases out
  · simp only [core,Bool.false_eq_true,ite_false,mem_limits,false_and,or_false]
    tauto
  rw [core,ite_eq_left rfl,Finset.mem_sdiff,mem_slab]
  grind

variable {out : Bool} {U : Finset Site}

theorem translated (h : d.Local n out U) (ha : a ≤ n) :
    move (d.offset a) U ∩ d.guard (3*n) = d.core n out ∪ d.slab a := by
  ext x
  by_cases hx : x ∈ d.guard (3*n)
  · obtain ⟨y,rfl⟩ := (Equiv.addLeft (d.offset a)).surjective x
    change d.offset a + y ∈ d.guard (3*n) at hx
    change d.offset a + y ∈ _ ↔ d.offset a + y ∈ _
    rw [Finset.mem_inter,mem_move,Finset.mem_union,d.core_on out hx,mem_slab,row_add,height_add,
      h y (d.padding ha hx)]
    grind
  have hc : x ∉ d.core n out := fun hh => hx (d.core_subset _ _ hh)
  have hs : x ∉ d.slab a := fun hh => hx (d.slab_subset (by omega) hh)
  simp [hx,hc,hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Strip.Face
