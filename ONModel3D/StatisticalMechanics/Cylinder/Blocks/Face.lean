module

public import ONModel3D.StatisticalMechanics.Cylinder.Blocks.Box
import Mathlib.Tactic

/-! Slicing a lattice cube into oriented lines for the flux cancellation on opposite faces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Blocks

open Finset MeasureTheory Filter
open FixedCenter.Large (prismMap)
open FixedCenter.Large.Spectrum (step)
open QuantumFieldTheory.SpinField.Critical
open PhaseDiagram
open scoped InnerProductSpace Topology

open Typical (cube mem_cube)

def face (k : ℕ) (d : Fin 3) : Finset Site :=
  Fintype.piFinset fun j : Fin 3 => if j = d then {(0:ℤ)} else Ico (0:ℤ) k

theorem mem_face {k : ℕ} {d : Fin 3} {x : Site} :
    x ∈ face k d ↔ x d = 0 ∧ ∀ j, j ≠ d → 0 ≤ x j ∧ x j < k := by
  rw [face, Fintype.mem_piFinset]
  constructor
  · intro h
    exact ⟨by simpa using h d, fun j hj => by simpa [hj] using h j⟩
  · rintro ⟨h, hh⟩ j
    by_cases hj : j = d
    · subst j
      simp [h]
    · simpa [hj] using hh j hj

theorem face_card (k : ℕ) (d : Fin 3) : (face k d).card = k^2 := by
  rw [face, Fintype.card_piFinset]
  fin_cases d <;> simp [Fin.prod_univ_three, sq]

def point (d : Fin 3) (y : Site) (l : ℕ) : Site := y + l • Pi.single d 1

theorem point_apply (d j : Fin 3) (y : Site) (l : ℕ) :
    point d y l j = y j + if j = d then (l : ℤ) else 0 := by
  simp [point, Pi.single_apply]

theorem sum_cube (k : ℕ) (d : Fin 3) (F : Site → ℝ) :
    ∑ x ∈ cube k, F x = ∑ y ∈ face k d, ∑ l ∈ range k, F (point d y l) := by
  symm
  rw [← sum_product']
  refine sum_bij (fun q _ => point d q.1 q.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨y,l⟩ hq
    obtain ⟨hy,hl⟩ := mem_product.mp hq
    change y ∈ face k d at hy
    have h := mem_face.mp hy
    have hl' : l < k := mem_range.mp hl
    refine mem_cube.mpr fun j => ?_
    by_cases hj : j = d
    · subst j
      simp [point_apply, h.1, hl']
    · simpa [point_apply, hj] using h.2 j hj
  · rintro ⟨x,l⟩ hx ⟨y,m⟩ hy he
    have hx' : x d = 0 := (mem_face.mp (mem_product.mp hx).1).1
    have hy' : y d = 0 := (mem_face.mp (mem_product.mp hy).1).1
    change point d x l = point d y m at he
    have hh : l = m := by simpa [point_apply, hx', hy'] using congrFun he d
    subst m
    exact Prod.ext (add_right_cancel he) rfl
  · intro x hx
    let y := Function.update x d 0
    have hu : y ∈ face k d := by
      apply mem_face.mpr
      refine ⟨Function.update_self _ _ _, fun j hj => ?_⟩
      simpa only [y, Function.update_of_ne hj] using mem_cube.mp hx j
    have hd := mem_cube.mp hx d
    refine ⟨(y, (x d).toNat), mem_product.mpr ⟨hu, mem_range.mpr (by dsimp; omega)⟩, ?_⟩
    funext j
    by_cases hj : j = d
    · subst j
      simp [point_apply, y, hd.1]
    · simp [point_apply, y, hj]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Blocks
end
