module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Valuation.Grid
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Expand a strip projection as a signed sum of adjacent pairs
and individual levels. Near a fixed label the number of indices
is independent of the total number of strips. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Boundary

open Finset
open Refined.Valuation

variable {ι : Type*} [DecidableEq ι]
    {p q : Grid ι} {a : Strips ι} {i j : ι} {S T U E A B X : Finset ι}
    {f g : Finset ι → ℝ} {d k l : ℕ}

/-- The initial strip, a single strip or two consecutive strips. -/
abbrev Slot := Option (ℕ × Bool)

def slots (a : Strips ι) : Finset Slot :=
  insert none ((range a.last ×ˢ (univ : Finset Bool)).image some)

def coefficient : Slot → ℝ
  | none => 1
  | some (_,false) => -1
  | some (_,true) => 1

def band (a : Strips ι) (e : Slot) (S : Finset ι) : Finset ι :=
  match e with
  | none => a.level 0 S
  | some (k,false) => a.level k S
  | some (k,true) => a.two k S

variable {e : Slot}

theorem abs_coefficient (e : Slot) : |coefficient e| = 1 := by
  rcases e with _|⟨k,_|_⟩ <;> simp [coefficient]

theorem band_subset (a : Strips ι) (e : Slot) (S : Finset ι) : band a e S ⊆ S := by
  rcases e with _|⟨k,_|_⟩
  · exact filter_subset ..
  · exact filter_subset ..
  rw [band,a.two_filter]
  exact filter_subset ..

theorem band_mem : i ∈ band a e S ↔ i ∈ S ∧ i ∈ band a e {i} := by
  rcases e with _|⟨k,_|_⟩ <;> simp [band,Strips.level,Strips.two_filter]

theorem close_of_band (hi : i ∈ band a e S) (hj : j ∈ band a e T) :
    a.close i j := by
  rcases e with _|⟨k,_|_⟩ <;>
    simp only [band,Strips.level,Strips.two_filter,mem_filter] at hi hj <;>
    unfold Strips.close <;> omega

theorem projection (a : Strips ι) (f : Finset ι → ℝ) (S : Finset ι) :
    a.project f S = ∑ e ∈ slots a, coefficient e * f (band a e S) := by
  unfold slots
  rw [sum_insert (by simp),sum_image (by exact fun _ _ _ _ h => Option.some.inj h),
    sum_product]
  simp only [Strips.project,coefficient,band,one_mul]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  simp only [Fintype.sum_bool]
  ring

def near (k d : ℕ) : Finset Slot :=
  insert none ((Icc (k-(d+1)) (k+d) ×ˢ (univ : Finset Bool)).image some)

theorem card_near (k d : ℕ) : (near k d).card ≤ 4*d+5 := by
  refine (card_insert_le ..).trans ?_
  refine (Nat.add_le_add_right card_image_le 1).trans ?_
  rw [card_product,card_univ,Fintype.card_bool,Nat.card_Icc]
  omega

theorem near_of_band (hi : i ∈ band a e S)
    (h : a.label i ≤ k+d) (h' : k ≤ a.label i+d) : e ∈ near k d := by
  rcases e with _|⟨l,b⟩
  · exact mem_insert_self ..
  refine mem_insert_of_mem (mem_image.mpr ⟨(l,b),mem_product.mpr
    ⟨mem_Icc.mpr ?_,mem_univ _⟩,rfl⟩)
  cases b <;> simp only [band,Strips.level,Strips.two_filter,mem_filter] at hi <;> omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Boundary
