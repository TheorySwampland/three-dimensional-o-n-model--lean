module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Gluing
import Mathlib.Tactic.FinCases

/-! Double selected rectangular tiles by reflecting along every boundary
between a retained tile and an omitted one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Pillow

variable {N : ℕ+}

abbrev Tile (N : ℕ+) := ZMod N.val × ZMod N.val

def shape (W H : ZMod N.val → ℕ+) (keep : Finset (Tile N)) : Shape (↥keep × Bool) :=
  fun x => ![W x.1.val.1,H x.1.val.2]

def target (j : Fin 2) (forward side : Bool) (p : Tile N) : Tile N :=
  let t : ZMod N.val := if side = forward then -1 else 1
  if j = 0 then (p.1+t,p.2) else (p.1,p.2+t)

private theorem target_inverse (j : Fin 2) (forward side : Bool) (p : Tile N) :
    target j (!forward) side (target j forward side p) = p := by
  cases forward <;> cases side <;> fin_cases j <;> simp [target,add_assoc]

private theorem target_flip (j : Fin 2) (forward side : Bool) (p : Tile N) :
    target j (!forward) (!side) p = target j forward side p := by
  cases forward <;> cases side <;> rfl

def advance (keep : Finset (Tile N)) (j : Fin 2) (forward : Bool)
    (x : ↥keep × Bool) : ↥keep × Bool :=
  if h : target j forward x.2 x.1.val ∈ keep then (⟨_,h⟩,x.2) else (x.1,!x.2)

theorem advance_inverse (keep : Finset (Tile N)) (j : Fin 2) (forward : Bool)
    (x : ↥keep × Bool) : advance keep j (!forward) (advance keep j forward x) = x := by
  rcases x with ⟨⟨p,hp⟩,s⟩
  by_cases h : target j forward s p ∈ keep
  · have he : advance keep j forward (⟨p,hp⟩,s) = (⟨target j forward s p,h⟩,s) :=
      dite_eq_left h
    rw [he]
    simp only [advance, target_inverse, dite_eq_left hp]
  · have he : advance keep j forward (⟨p,hp⟩,s) = (⟨p,hp⟩,!s) := dite_eq_right h
    rw [he]
    simp only [advance, target_flip, dite_eq_right h, Bool.not_not]

def across (keep : Finset (Tile N)) (j : Fin 2) : Equiv.Perm (↥keep × Bool) where
  toFun := advance keep j true
  invFun := advance keep j false
  left_inv := advance_inverse keep j true
  right_inv := advance_inverse keep j false

def reflect (keep : Finset (Tile N)) (j : Fin 2) (x : ↥keep × Bool) : Bool :=
  if target j true x.2 x.1.val ∈ keep then false else true

def gluing (W H : ZMod N.val → ℕ+) (keep : Finset (Tile N)) :
    Gluing (shape W H keep) where
  across := across keep
  reflect := reflect keep
  width j x k hk := by
    change shape W H keep (advance keep j true x) k = shape W H keep x k
    unfold advance
    split
    · fin_cases j <;> fin_cases k <;> first | exact (hk rfl).elim | simp [shape,target]
    · rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Pillow
end
