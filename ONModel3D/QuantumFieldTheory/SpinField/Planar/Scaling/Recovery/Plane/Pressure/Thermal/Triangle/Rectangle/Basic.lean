module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Board
import Mathlib.Tactic.Ring

/-! A rectangular spin sum with four open edge labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle

open scoped Classical

abbrev RectField (p q : ℕ+) (C : Type) := Fin p.val → Wire q C

variable {C : Type}

def rectThrough (p q : ℕ+) (B : C → C → ℝ) (Q : RectField p q C) : ℝ :=
  ∏ i, ∏ j, if i.val+1 < p.val then B (Q i j) (Q (i+1) j) else 1

def rectBulk (p q : ℕ+) (V : C → ℝ) (B : C → C → ℝ) (Q : RectField p q C) : ℝ :=
  (∏ i, ∏ j, V (Q i j)) * rectThrough p q B Q * rectThrough q p B (fun j i => Q i j)

def rectWeight (p q : ℕ+) (V : C → ℝ) (B E : C → C → ℝ)
    (x y : Wire q C) (t u : Wire p C) (Q : RectField p q C) : ℝ :=
  rectBulk p q V B Q * (∏ j, E (Q 0 j) (x j)) * (∏ j, E (Q (deep p) j) (y j)) *
    (∏ i, E (Q i 0) (t i)) * (∏ i, E (Q i (deep q)) (u i))

def rect [Fintype C] (p q : ℕ+) (V : C → ℝ) (B E : C → C → ℝ)
    (x y : Wire q C) (t u : Wire p C) : ℝ :=
  (Fintype.card (RectField p q C) : ℝ)⁻¹ * ∑ Q, rectWeight p q V B E x y t u Q

theorem rect_square [Fintype C] (m : ℕ+) (V : C → ℝ) (B E : C → C → ℝ) (x y t u : Wire m C) :
    rect m m V B E x y t u =
      (Fintype.card (Field m C) : ℝ)⁻¹ * ∑ Q : Field m C,
        bulk m V B Q * (∏ j, E (Q 0 j) (x j)) * (∏ j, E (Q (deep m) j) (y j)) *
          (∏ i, E (Q i 0) (t i)) * (∏ i, E (Q i (deep m)) (u i)) := rfl

theorem rect_swap [Fintype C] (p q : ℕ+) (V : C → ℝ) (B E : C → C → ℝ)
    (x y : Wire q C) (t u : Wire p C) :
    rect p q V B E x y t u = rect q p V B E t u x y := by
  let e : RectField p q C ≃ RectField q p C :=
    ⟨fun Q j i => Q i j, fun Q i j => Q j i, fun _ => rfl, fun _ => rfl⟩
  unfold rect
  rw [Fintype.card_congr e]
  congr 1
  refine Fintype.sum_equiv e _ _ fun Q => ?_
  simp only [rectWeight,rectBulk,e,Equiv.coe_fn_mk]
  rw [Finset.prod_comm (s := Finset.univ) (t := Finset.univ)]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle
end
