module

public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Spread.Leg
import Mathlib.Tactic

/-! From points with distinct b coordinates, move first in direction
a = b+1, then finish in the plane of the new a coordinate. A common
offset of the endpoints keeps all the first legs, and separately
all the terminal planes, pairwise disjoint. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Spread

open Finset Typical Resistance.Geometry

variable {s H : ℕ} {x v : Site} {b : Fin 3}

def line (b : Fin 3) (x v : Site) := leg x (b+1) v

def plane (b : Fin 3) (x v : Site) : Finset Site :=
  let y := advance x (b+1) v
  leg y b v ∪ leg (advance y b v) (b+2) v

def path (b : Fin 3) (x v : Site) := line b x v ∪ plane b x v

private theorem axes (b j : Fin 3) : j = b+1 ∨ j = b ∨ j = b+2 := by
  revert b j
  decide

private theorem distinct (b : Fin 3) : b+1 ≠ b ∧ b+2 ≠ b+1 ∧ b+2 ≠ b := by
  revert b
  decide

private theorem finish (b : Fin 3) (x v : Site) :
    advance (advance (advance x (b+1) v) b v) (b+2) v = x + v := by
  obtain ⟨h,h',h''⟩ := distinct b
  funext j
  rcases axes b j with rfl|rfl|rfl
  · rw [advance_fixed h',advance_fixed h.symm]
    simp [advance]
  · rw [advance_fixed h'']
    simp [advance,Ne.symm h]
  simp [advance,h',h'']

theorem route (b : Fin 3) (x : Site) (hv : v ∈ cube s) :
    ∃ U ⊆ path b x v, Sign.Route Adj x (x+v) U := by
  obtain ⟨U,hU,p⟩ := walk x (b+1) hv
  obtain ⟨V,hV,q⟩ := walk (advance x (b+1) v) b hv
  obtain ⟨W,hW,r⟩ := walk (advance (advance x (b+1) v) b v) (b+2) hv
  rw [finish] at r
  obtain ⟨S,hS,a⟩ := q.join r
  obtain ⟨T,hT,c⟩ := p.join a
  exact ⟨T,hT.trans (union_subset_union hU (hS.trans (union_subset_union hV hW))),c⟩

theorem path_card (b : Fin 3) (x : Site) (hv : v ∈ cube s) :
    (path b x v).card ≤ 3*s := by
  let y := advance x (b+1) v
  have hp : (plane b x v).card ≤ s+s :=
    (card_union_le _ _).trans (Nat.add_le_add (leg_card y b hv)
      (leg_card (advance y b v) (b+2) hv))
  exact ((card_union_le _ _).trans (Nat.add_le_add (leg_card x (b+1) hv) hp)).trans (by omega)

theorem path_box (b : Fin 3) (hx : x ∈ box H) (hv : v ∈ cube s) :
    path b x v ⊆ box (H+s+s+s) := by
  have hy := advance_box hx (b+1) hv
  have hm : Monotone box := monotone_nat_of_le_succ PhaseDiagram.Pressure.box_succ
  exact union_subset ((leg_box hx _ hv).trans (hm (by omega)))
    (union_subset ((leg_box hy _ hv).trans (hm (by omega)))
      (leg_box (advance_box hy _ hv) _ hv))

/-- Shift only the first leg, by at most twenty times the local radius parameter. -/
def dest (H : ℕ) (b : Fin 3) (x v : Site) : Site :=
  v + Pi.single (b+1) ((10:ℤ)*H + x b - x (b+1))

theorem dest_injective (H : ℕ) (b : Fin 3) (x : Site) : Function.Injective (dest H b x) :=
  fun _ _ h => add_right_cancel h

theorem dest_mem (b : Fin 3) (hs : 20*H ≤ s) (hx : x ∈ box (5*H)) (hv : v ∈ cube s) :
    dest H b x v ∈ cube (2*s) := by
  refine mem_cube.mpr fun j => ?_
  have h₀ := mem_cube.mp hv j
  by_cases hj : j = b+1
  · subst j
    simp only [dest,Pi.add_apply,Pi.single_eq_same]
    have := coord hx b
    have := coord hx (b+1)
    omega
  rw [dest,Pi.add_apply,Pi.single_eq_of_ne hj]
  omega

theorem line_coord {z : Site} (hz : z ∈ line b x v) : z b = x b :=
  leg_fixed (distinct b).1 hz

theorem plane_coord {z : Site} (hz : z ∈ plane b x (dest H b x v)) :
    z (b+1) = v (b+1) + 10*H + x b := by
  have he : z (b+1) = advance x (b+1) (dest H b x v) (b+1) := by
    rcases mem_union.mp hz with h|h
    · exact leg_fixed (distinct b).1.symm h
    rw [leg_fixed (distinct b).2.1 h,advance_fixed (distinct b).1.symm]
  rw [he]
  simp only [advance,dest,Pi.add_apply,Pi.single_eq_same]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Spread
