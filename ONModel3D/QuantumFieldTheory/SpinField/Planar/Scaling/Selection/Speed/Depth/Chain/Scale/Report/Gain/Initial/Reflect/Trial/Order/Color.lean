module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
public import ONModel3D.StatisticalMechanics.Translation
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith

/-! Read the exterior first and order the interior by residue classes.
Any two distinct sites within t of each other have different colors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial

open Finset StatisticalMechanics
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open scoped Classical

variable {u t m n R : ℕ} {i j v : Site}

theorem in_window : j ∈ move i (box t) ↔ ∀ a, |j a - i a| ≤ (t:ℤ) := by
  have he : j ∈ move i (box t) ↔ j-i ∈ box t := by
    rw [← mem_move i (j-i),add_sub_cancel]
  rw [he,box_mem_iff]
  simp only [Pi.sub_apply,abs_le]

def residue (t : ℕ) (z : ℤ) : Fin (t+1) :=
  ⟨(z % ((t:ℤ)+1)).toNat,by
    have h := Int.emod_lt_of_pos z (show 0 < (t:ℤ)+1 by omega)
    omega⟩

private theorem residue_eq {x y : ℤ} (h : |x-y| ≤ (t:ℤ)) (he : residue t x = residue t y) : x = y := by
  let d : ℤ := t+1
  have hd : 0 < d := by unfold d; omega
  have he' : x % d = y % d := by
    have h₁ : (x % d).toNat = (y % d).toNat := congrArg Fin.val he
    have h₂ := Int.emod_nonneg x hd.ne'
    have h₃ := Int.emod_nonneg y hd.ne'
    omega
  have hx := Int.emod_add_mul_ediv x d
  have hy := Int.emod_add_mul_ediv y d
  have ht : d = (t:ℤ)+1 := rfl
  rw [abs_le] at h
  rcases lt_trichotomy (x / d) (y / d) with ha | ha | ha
  · have hb := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt ha) hd.le
    rw [mul_add,mul_one] at hb
    omega
  · rw [ha,he'] at hx
    omega
  · have hb := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt ha) hd.le
    rw [mul_add,mul_one] at hb
    omega

def paint (t : ℕ) := Fintype.equivFin (Fin 3 → Fin (t+1))

/-- Exterior sites have grade zero. -/
def grade (u t : ℕ) (i : Site) : ℕ :=
  if i ∈ box u then (paint t fun a => residue t (i a)).val + 1 else 0

theorem grade_out (t : ℕ) (hi : i ∉ box u) : grade u t i = 0 := ite_eq_right hi

theorem grade_pos (t : ℕ) (hi : i ∈ box u) : 0 < grade u t i := by
  rw [grade,ite_eq_left hi]
  exact Nat.succ_pos _

theorem grade_le (u t : ℕ) (i : Site) : grade u t i ≤ (t+1)^3 := by
  by_cases hi : i ∈ box u
  · rw [grade,ite_eq_left hi]
    have h := (paint t fun a => residue t (i a)).isLt
    simpa only [Fintype.card_fun,Fintype.card_fin] using Nat.succ_le_of_lt h
  rw [grade_out t hi]
  exact Nat.zero_le _

theorem grade_distinct (hi : i ∈ box u) (hne : i ≠ j) (hj : j ∈ move i (box t)) :
    grade u t i ≠ grade u t j := by
  intro h
  by_cases hu : j ∈ box u
  · simp only [grade,ite_eq_left hi,ite_eq_left hu,Nat.add_right_cancel_iff] at h
    have he := (paint t).injective (Fin.ext h)
    exact hne (funext fun a => (residue_eq (in_window.mp hj a) (congrFun he a).symm).symm)
  rw [grade_out t hu] at h
  exact (grade_pos t hi).ne' h

/-- The second coordinate fixes the order within a color. -/
def rank (u t : ℕ) (i : Site) : ℕ ×ₗ ℕ :=
  toLex (grade u t i,(Countable.exists_injective_nat Site).choose i)

theorem rank_injective (u t : ℕ) : Function.Injective (rank u t) :=
  fun _ _ he => (Countable.exists_injective_nat Site).choose_spec (congrArg (fun x => (ofLex x).2) he)

theorem rank_before (t : ℕ) (hi : i ∈ box u) (hj : j ∉ box u) : rank u t j < rank u t i :=
  Prod.Lex.lt_iff.mpr (.inl (show grade u t j < grade u t i by rw [grade_out t hj]; exact grade_pos t hi))

theorem grade_before (hi : i ∈ box u) (hj : j ∈ move i (box t)) (h : rank u t j < rank u t i) :
    grade u t j < grade u t i := by
  rcases Prod.Lex.lt_iff.mp h with h' | h'
  · exact h'
  exact absurd h'.1.symm (grade_distinct hi (fun he => h.ne (congrArg _ he.symm)) hj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
