module

public import ONModel3D.StatisticalMechanics.Cylinder.Diagonal.Seam
import Mathlib.Tactic

/-! Identify the twisted rectangular prism with twice as many diagonal layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Diagonal

open MeasureTheory PhaseDiagram
open scoped Matrix InnerProductSpace

variable {N L : ℕ+} {P : Type}

def shrink (L : ℕ+) : Long L →+* ZMod L.val :=
  ZMod.castHom (Nat.dvd_mul_left L.val 2) (ZMod L.val)

/-- Diagonal layer number modulo 2L and the original time modulo L. -/
def place (u : Box L) : Fin (2*L.val) × Square L :=
  ((ZMod.finEquiv (2*L.val)).symm (u.1 + ↑u.2.1.val), ![shrink L u.1, u.2.2])

theorem place_injective (L : ℕ+) : Function.Injective (place (L := L)) := by
  rintro ⟨s,u,x⟩ ⟨t,v,y⟩ h
  have h₁ : s + (u.val : Long L) = t + ↑v.val :=
    (ZMod.finEquiv (2*L.val)).symm.injective (congrArg Prod.fst h)
  have h₂ : shrink L s = shrink L t := congrFun (congrArg Prod.snd h) 0
  have h₃ : x = y := congrFun (congrArg Prod.snd h) 1
  have h₄ := congrArg (shrink L) h₁
  simp only [map_add, map_natCast, ZMod.natCast_zmod_val, h₂] at h₄
  have hu := add_left_cancel h₄
  subst v
  have ht := add_right_cancel h₁
  rw [ht, h₃]

def cover (L : ℕ+) : Box L ≃ Fin (2*L.val) × Square L :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨place_injective L, by
      simp [Box, Periodic.T, Square, ZMod.card, sq]⟩)

theorem cover_apply (u : Box L) : cover L u = place u := rfl

theorem carry (x : ZMod L.val) :
    (if x.val + 1 = L.val then (L.val : Long L) else 0) + ↑(x+1).val = ↑x.val + 1 := by
  have he : x+1 = ((x.val + 1 : ℕ) : ZMod L.val) := by simp
  by_cases h : x.val + 1 = L.val
  · rw [ite_eq_left h, he, h, ZMod.natCast_self, ZMod.val_zero, Nat.cast_zero, add_zero,
      ← Nat.cast_succ, Nat.succ_eq_add_one, h]
  have hl : x.val + 1 < L.val := by have := x.val_lt; omega
  rw [ite_eq_right h, he, ZMod.val_natCast_of_lt hl, Nat.cast_succ, zero_add]

theorem cover_time (u : Box L) :
    cover L (u + (1,0,0)) = ((cover L u).1+1, (cover L u).2 + delta L 1) := by
  rcases u with ⟨t,x,y⟩
  apply Prod.ext
  · simp [cover_apply, place, add_right_comm t (1 : Long L)]
  funext i
  fin_cases i <;> simp [cover_apply, place, delta]

theorem cover_side (u : Box L) :
    cover L (across (L.val : Long L) u) = ((cover L u).1+1, (cover L u).2) := by
  rcases u with ⟨t,x,y⟩
  apply Prod.ext
  · simp only [across, cover_apply, place]
    rw [add_assoc, carry, ← add_assoc, RingEquiv.symm_apply_eq,
      FixedCenter.Large.Fold.finEquiv_add_one, RingEquiv.apply_symm_apply]
  funext i
  fin_cases i <;> simp [cover_apply, place, across, apply_ite (shrink L)]

theorem cover_last (u : Box L) :
    cover L (u + (0,0,1)) = ((cover L u).1, (cover L u).2 + Pi.single 1 1) := by
  rcases u with ⟨t,x,y⟩
  apply Prod.ext
  · simp [cover_apply, place]
  funext i
  fin_cases i <;> simp [cover_apply, place]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Diagonal
end
