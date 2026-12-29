module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Island.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Island.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Square.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Classical information from a bounded set of cells

The centres are measured relative to an arbitrary site. Only the cells
meeting the near end need room inside the free cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Separate

open StatisticalMechanics
open Arm.Opening.Guard (cell cells cell_mem cell_near mem_box mem_cube)
open Prior (cmi)
open Prior.Square (Blocked cmi_eq blocks)
open Plane (sample)

variable {n k : ℕ} {l C : ℝ} {a : Site} {J P Q : Finset Site}

/-- The time coordinate of a roof uses a bounded interval of cells,
independently of the two horizontal coordinates. -/
def columns (k : ℕ) : Finset Site :=
  Fintype.piFinset fun i => if i = 0 then Finset.Icc (-20) 20 else
    Finset.Icc (-(k:ℤ)-1) (k+1)

theorem columns_card (k : ℕ) :
    ((columns k).card : ℝ) = 41 * (2*(k:ℝ)+3)^2 := by
  have he : (Finset.Icc (-(k:ℤ)-1) (k+1)).card = 2*k+3 := by
    rw [Int.card_Icc]
    omega
  have h : (columns k).card = 41 * (2*k+3)^2 := by
    simp [columns, Fintype.card_piFinset, Fin.prod_univ_succ, he, sq]
  exact_mod_cast h

private theorem column_mem {x : Site} (hl : 0 < l) (h : ‖x - a‖ ≤ k*l)
    (h₀ : |((x 0 : ℝ) - a 0)| ≤ 18*l) : cell l (x - a) ∈ columns k := by
  refine Fintype.mem_piFinset.mpr fun i => ?_
  by_cases hi : i = 0
  · subst i
    simp only [ite_true, Finset.mem_Icc, cell, Pi.sub_apply, Int.cast_sub]
    refine ⟨Int.le_floor.mpr ((le_div_iff₀ hl).mpr ?_), ?_⟩
    · push_cast
      linarith only [hl, (abs_le.mp h₀).1]
    have h₁ : ⌊((x 0 : ℝ) - a 0)/l⌋ ≤ (18:ℤ) :=
      Int.floor_le_iff.mpr ((div_lt_iff₀ hl).mpr (by
        push_cast
        linarith only [hl, (abs_le.mp h₀).2]))
    omega
  simp only [hi, ↓reduceIte]
  have hh := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (cell_mem hl h) i)
  refine Finset.mem_Icc.mpr ?_
  push_cast at hh
  omega


theorem grid (hb : Blocked n C) (hc : 0 ≤ C) (hl : 1 ≤ l)
    (hj : J ⊆ box n) (hp : P ⊆ box n) (hq : Q ⊆ box n)
    (hs : Prior.Sheet.Covered 2 1 (J ∪ P))
    (h₁ : Disjoint P J) (h₂ : Disjoint Q J)
    (hd : ∀ x ∈ P, ∀ y ∈ Q, 4*l < ‖x - y‖)
    (hw : ∀ x ∈ P, ‖x‖ + 16*l ≤ n)
    (ha : ∀ x ∈ P, ‖x - a‖ ≤ k*l)
    (ht : ∀ x ∈ P, |(x 0 : ℝ) - a 0| ≤ 18*l) :
    cmi (sample n) J P Q ≤ (columns k).card * C := by
  have hl₀ := zero_lt_one.trans_le hl
  let c (x : Site) := cell l (x - a)
  rw [cmi_eq]
  refine blocks (Prior.entropy (sample n)) J P Q (columns k) c hc h₁
    (fun x hx => column_mem hl₀ (ha x hx) (ht x hx)) ?_
  intro j _ I _ hi hdI hne
  obtain ⟨o, ho⟩ := hne
  obtain ⟨hoP, ho'⟩ := Finset.mem_filter.mp ho
  have hL := (Nat.ceil_lt_add_one hl₀.le).le
  have hL' : 1 ≤ ⌈l⌉₊ := Nat.one_le_ceil_iff.mpr hl₀
  have hpq : Disjoint P Q := Finset.disjoint_left.mpr fun x hx hy => by
    have h := hd x hx x hy
    rw [sub_self, norm_zero] at h
    linarith only [h, hl]
  rw [← cmi_eq]
  refine hb _ o hL' (fun x hx => mem_box.mpr ?_) I _ Q
    (hi.trans (Finset.union_subset hj hp)) (hs.mono hi) ?_ hq ?_ hdI ?_
  · have h := mem_cube.mp hx
    push_cast at h
    linarith only [h, hL, hl, hw o hoP, norm_sub_norm_le x o]
  · intro x hx
    obtain ⟨_, hx'⟩ := Finset.mem_filter.mp hx
    have h := cell_near hl₀ (show cell l (x - a) = cell l (o - a) from hx'.trans ho'.symm)
    rw [sub_sub_sub_cancel_right] at h
    exact mem_cube.mpr (h.trans (Nat.le_ceil _))
  · refine Finset.disjoint_left.mpr fun x hx hy => ?_
    have h := mem_cube.mp hy
    push_cast at h
    rw [norm_sub_rev] at h
    linarith only [hL, hl, h, hd o hoP x hx]
  · exact Finset.disjoint_of_subset_right hi (Finset.disjoint_union_right.mpr ⟨h₂, hpq.symm⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Separate
end
