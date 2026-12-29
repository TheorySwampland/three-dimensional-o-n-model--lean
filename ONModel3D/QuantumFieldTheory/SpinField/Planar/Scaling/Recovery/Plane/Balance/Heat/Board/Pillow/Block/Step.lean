module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Block
import Mathlib.Tactic.FinCases

/-! The partial successor in the block coordinates of either sheet.
At an omitted neighbour the actual doubled edge joins the mirror site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow

open Pressure.Thermal (Cell Gluing flip)
open Pressure.Thermal.Pillow (Tile shape gluing target advance reflect)

variable {N : ℕ+} (W H : ZMod N.val → ℕ+) (keep : Finset (Tile N))

def coordinate (x : Block W H keep) : Fin 2 → ℕ := ![x.2.1.val,x.2.2.val]

theorem coordinate_lt (s : Bool) (x : Block W H keep) (j : Fin 2) :
    coordinate W H keep x j < (shape W H keep (x.1,s) j).val := by
  fin_cases j
  · exact x.2.1.isLt
  · exact x.2.2.isLt

theorem sheet_coordinate (s : Bool) (x : Block W H keep) (j : Fin 2) :
    (sheet W H keep s x).coord j = (coordinate W H keep x j : ℤ) := by
  fin_cases j <;> rfl

def pack (s : Bool) (p : ↥keep) (u : Fin 2 → ℕ)
    (hu : ∀ k, u k < (shape W H keep (p,s) k).val) : Block W H keep :=
  ⟨p,⟨u 0,hu 0⟩,⟨u 1,hu 1⟩⟩

@[simp] theorem pack_tile (s : Bool) (p : ↥keep) (u : Fin 2 → ℕ) (hu) :
    (pack W H keep s p u hu).1 = p := rfl

@[simp] theorem pack_coordinate (s : Bool) (p : ↥keep) (u : Fin 2 → ℕ) (hu)
    (j : Fin 2) : coordinate W H keep (pack W H keep s p u hu) j = u j := by
  fin_cases j <;> rfl

def stepAt (s : Bool) (j : Fin 2) (p : ↥keep) : Option ↥keep :=
  if h : target j true s p.val ∈ keep then some ⟨_,h⟩ else none

def step (j : Fin 2) (p : ↥keep) : Option ↥keep := stepAt keep false j p

theorem across_width (s : Bool) (j : Fin 2) (p : ↥keep)
    (hn : target j true s p.val ∈ keep) {k : Fin 2} (hk : k ≠ j) :
    shape W H keep (⟨target j true s p.val,hn⟩,s) k = shape W H keep (p,s) k := by
  have he := (gluing W H keep).width j (p,s) k hk
  change shape W H keep (advance keep j true (p,s)) k = _ at he
  rwa [advance,dite_eq_left hn] at he

def advanceRaw (s : Bool) (j : Fin 2) (x : Block W H keep) : Option (Block W H keep) :=
  let u := coordinate W H keep x
  if h : u j + 1 < (shape W H keep (x.1,s) j).val then
    some (pack W H keep s x.1 (Function.update u j (u j+1)) (by
      intro k
      by_cases hk : k = j
      · subst k
        rwa [Function.update_self]
      · rw [Function.update_of_ne hk]
        exact coordinate_lt W H keep s x k))
  else if hn : target j true s x.1.val ∈ keep then
    some (pack W H keep s ⟨target j true s x.1.val,hn⟩ (Function.update u j 0) (by
      intro k
      by_cases hk : k = j
      · subst k
        rw [Function.update_self]
        exact (shape W H keep _ _).pos
      · rw [Function.update_of_ne hk,across_width W H keep s j x.1 hn hk]
        exact coordinate_lt W H keep s x k))
  else none

def forward (j : Fin 2) (x : Block W H keep) : Option (Block W H keep) :=
  advanceRaw W H keep false j x

theorem advanceRaw_none_iff (s : Bool) (j : Fin 2) (x : Block W H keep) :
    advanceRaw W H keep s j x = none ↔
      (shape W H keep (x.1,s) j).val ≤ coordinate W H keep x j+1 ∧
        target j true s x.1.val ∉ keep := by
  unfold advanceRaw
  by_cases h : coordinate W H keep x j+1 < (shape W H keep (x.1,s) j).val
  · rw [dite_eq_left h]
    simp [not_le.mpr h]
  · rw [dite_eq_right h]
    by_cases hn : target j true s x.1.val ∈ keep
    · rw [dite_eq_left hn]
      simp [hn]
    · rw [dite_eq_right hn]
      exact iff_of_true rfl ⟨le_of_not_gt h,hn⟩

theorem forward_none_iff (j : Fin 2) (x : Block W H keep) :
    forward W H keep j x = none ↔
      (shape W H keep (x.1,false) j).val ≤ coordinate W H keep x j+1 ∧
        target j true false x.1.val ∉ keep :=
  advanceRaw_none_iff W H keep false j x

theorem step_sheet (s : Bool) (j : Fin 2) (x : Block W H keep) :
    (surface W H keep).step j (sheet W H keep s x) =
      match advanceRaw W H keep s j x with
      | some y => sheet W H keep s y
      | none => (surface W H keep).rev (sheet W H keep s x) := by
  let g := gluing W H keep
  let p := sheet W H keep s x
  let u := coordinate W H keep x
  have hp (k : Fin 2) : p.coord k = (u k : ℤ) := sheet_coordinate W H keep s x k
  have htile : p.tile = (x.1,s) := rfl
  change g.step j p = _
  by_cases h : u j+1 < (shape W H keep (x.1,s) j).val
  · have hi : p.coord j + 1 < (shape W H keep p.tile j).val := by
      rw [hp,htile]
      exact_mod_cast h
    obtain ⟨ht,hc⟩ := g.step_inner hi
    unfold advanceRaw
    rw [dite_eq_left h]
    apply Cell.ext
    · rw [ht,htile,sheet_tile,pack_tile]
    · intro k
      simp only [hc,sheet_coordinate,pack_coordinate]
      by_cases hk : k = j
      · subst k
        simp [hp,u]
      · simp [hk,hp,u]
  have hi : (shape W H keep p.tile j).val ≤ p.coord j + 1 := by
    rw [hp,htile]
    exact_mod_cast le_of_not_gt h
  by_cases hn : target j true s x.1.val ∈ keep
  · unfold advanceRaw
    rw [dite_eq_right h,dite_eq_left hn,g.step_outer hi]
    apply Cell.ext
    · change advance keep j true (x.1,s) = _
      rw [advance,dite_eq_left hn,sheet_tile,pack_tile]
    · intro k
      rw [sheet_coordinate,pack_coordinate]
      change (if k = j then 0 else flip (reflect keep j (x.1,s))
        (shape W H keep (x.1,s) k).val (p.coord k)) = _
      by_cases hk : k = j
      · subst k
        simp
      · simp [hk,reflect,hn,Pressure.Thermal.flip,hp,u]
  unfold advanceRaw
  rw [dite_eq_right h,dite_eq_right hn]
  apply step_switch W H keep j p
  rw [g.step_outer hi]
  change (advance keep j true (x.1,s)).2 ≠ s
  rw [advance,dite_eq_right hn]
  cases s <;> simp

theorem step_site (j : Fin 2) (x : Block W H keep) :
    (surface W H keep).step j (block W H keep x).val =
      match forward W H keep j x with
      | some y => (block W H keep y).val
      | none => (surface W H keep).rev (block W H keep x).val :=
  step_sheet W H keep false j x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow
end
