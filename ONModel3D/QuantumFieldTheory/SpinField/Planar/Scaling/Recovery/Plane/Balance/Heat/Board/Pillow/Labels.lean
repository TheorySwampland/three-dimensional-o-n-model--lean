module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Port
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Optimize.Definition

/-! The nested reflection labels of an active y face at each time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow

open Scaling.Equator.Loop.Time.Light.Slab
open Pressure.Thermal.Pillow (alternate four)

abbrev Active (d : ℕ+) (L n : ℕ) := Fin L → Fin d.val → Angular.Bits n

variable {X : Type}

/-- The three product levels select the within-row y face, row, and column. -/
def labels (D : Board.Double X) (d : ℕ+) (L n : ℕ)
    (e : (Bool × Bool × Bool × Fin d.val) ≃ D.Cut 1) :
    Optimize.F (Active d L n) ≃ (Fin L → D.Ports n 1) := by
  let split : Optimize.F (Active d L n) ≃ (Bool → Bool → Bool → Active d L n) :=
    (Equiv.boolArrowEquivProd _).symm.trans
      ((Equiv.refl Bool).arrowCongr ((Equiv.boolArrowEquivProd _).symm.trans
        ((Equiv.refl Bool).arrowCongr (Equiv.boolArrowEquivProd _).symm)))
  exact split.trans
    { toFun := fun f k y =>
        let p := e.symm y
        f p.1 p.2.1 p.2.2.1 k p.2.2.2
      invFun := fun f s r t k i => f k (e (s,r,t,i))
      left_inv := by
        intro f
        funext s r t k i
        change (let p := e.symm (e (s,r,t,i)); f p.1 p.2.1 p.2.2.1 k p.2.2.2) = f s r t k i
        rw [e.symm_apply_apply]
      right_inv := by
        intro f
        funext k y
        change f k (e (e.symm y)) = f k y
        rw [e.apply_symm_apply] }

theorem labels_apply (D : Board.Double X) (d : ℕ+) (L n : ℕ)
    (e : (Bool × Bool × Bool × Fin d.val) ≃ D.Cut 1)
    (u : Optimize.F (Active d L n)) (s r t : Bool) (k : Fin L) (i : Fin d.val) :
    labels D d L n e u k (e (s,r,t,i)) =
      let row := if s then u.2 else u.1
      let columns := if r then row.2 else row.1
      (if t then columns.2 else columns.1) k i := by
  simp [labels, Equiv.arrowCongr, Equiv.boolArrowEquivProd]

def innerLabels (d a b c : ℕ+) (L n : ℕ) :
    Optimize.F (Active d L n) ≃
      (Fin L → (surface (alternate d a) (alternate b c) four).Ports n 1) :=
  labels _ d L n (Port.inside d a b c)

def outerLabels (d a b c : ℕ+) (L n : ℕ) :
    Optimize.F (Active d L n) ≃
      (Fin L → (surface (alternate d a) (alternate b c) fourᶜ).Ports n 1) :=
  labels _ d L n (Port.outside d a b c)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow
end
