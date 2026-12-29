module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Gluing
import Mathlib.Tactic.FinCases

/-! Unfold a band that crosses at most one seam of a rectangular
surface. Signed coordinates have origin on the last site before the
seam. The transverse coordinate reverses on the other side when
the face identification calls for a reflection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal

open StatisticalMechanics PhaseDiagram

variable {I : Type} {D : Shape I}

def other (j : Fin 2) : Fin 2 := 1-j

theorem other_ne (j : Fin 2) : other j ≠ j := by fin_cases j <;> decide

theorem either_axis (j k : Fin 2) : k = j ∨ k = other j := by
  fin_cases j <;> fin_cases k <;> decide

theorem Cell.ext_axis {x y : Cell D} (j : Fin 2)
    (h : x.tile = y.tile) (hx : x.coord j = y.coord j)
    (hy : x.coord (other j) = y.coord (other j)) : x = y := by
  refine Cell.ext h fun k => ?_
  rcases either_axis j k with rfl|rfl
  · exact hx
  exact hy

def Cell.wrap (D : Shape I) (i : I) (j : Fin 2) (x y : ℤ) : Cell D where
  tile := i
  coord k := (if k = j then x else y) % (D i k).val
  valid k := by
    have hp : 0 < ((D i k).val : ℤ) := Int.ofNat_lt.mpr (D i k).property
    exact ⟨Int.emod_nonneg _ hp.ne',Int.emod_lt_of_pos _ hp⟩

def Within (n : ℕ) (x : ℤ) : Prop := -(n:ℤ) ≤ x ∧ x ≤ n

theorem within_zero (n : ℕ) : Within n 0 := by unfold Within; omega

structure Band (s : Gluing D) (j : Fin 2) (n : ℕ) where
  i : I
  x : ℤ
  y : ℤ
  lower : -((D i j).val:ℤ) < x - n
  upper : x + n < (D (s.across j i) j).val
  span : 2*n < (D i j).val
  bottom : 0 < y - n
  top : y + n + 1 < (D i (other j)).val

namespace Band

variable {s : Gluing D} {j : Fin 2} {n : ℕ} (b : Band s j n)

def side (u : ℤ) : I :=
  if b.x + u ≤ 0 then b.i else s.across j b.i

def normal (u : ℤ) : ℤ :=
  if b.x + u ≤ 0 then ((D b.i j).val:ℤ) - 1 + (b.x + u) else b.x + u - 1

def reverse (u : ℤ) : Bool :=
  if b.x + u ≤ 0 then false else s.reflect j b.i

def tangent (u v : ℤ) : ℤ :=
  flip (b.reverse u) (D b.i (other j)).val (b.y + v)

def cell (u v : ℤ) : Cell D :=
  Cell.wrap D (b.side u) j (b.normal u) (b.tangent u v)

theorem tile (u v : ℤ) : (b.cell u v).tile = b.side u := rfl

theorem length (u : ℤ) : D (b.side u) (other j) = D b.i (other j) := by
  unfold side
  split_ifs
  · rfl
  exact s.width j b.i _ (other_ne j)

theorem normal_bound {u : ℤ} (hu : Within n u) :
    0 ≤ b.normal u ∧ b.normal u < (D (b.side u) j).val := by
  have := b.lower
  have := b.upper
  unfold Within at hu
  unfold normal side
  split_ifs <;> omega

theorem tangent_bound (u : ℤ) {v : ℤ} (hv : Within n v) :
    0 ≤ b.tangent u v ∧ b.tangent u v + 1 < (D (b.side u) (other j)).val := by
  have := b.bottom
  have := b.top
  unfold Within at hv
  rw [b.length]
  unfold tangent flip
  split_ifs <;> omega

theorem normal_coord {u : ℤ} (v : ℤ) (hu : Within n u) :
    (b.cell u v).coord j = b.normal u := by
  simp only [cell,Cell.wrap,ite_true]
  exact Int.emod_eq_of_lt (b.normal_bound hu).1 (b.normal_bound hu).2

theorem tangent_coord (u : ℤ) {v : ℤ} (hv : Within n v) :
    (b.cell u v).coord (other j) = b.tangent u v := by
  have hb := b.tangent_bound u hv
  simp only [cell,Cell.wrap,ite_eq_right (other_ne j)]
  exact Int.emod_eq_of_lt hb.1 (by omega)

theorem injective {u u' v v' : ℤ} (hu : Within n u) (hu' : Within n u')
    (hv : Within n v) (hv' : Within n v') (he : b.cell u v = b.cell u' v') :
    u = u' ∧ v = v' := by
  have h₁ := congrArg (fun a : Cell D => a.coord j) he
  change (b.cell u v).coord j = (b.cell u' v').coord j at h₁
  rw [b.normal_coord _ hu,b.normal_coord _ hu'] at h₁
  have h : u = u' := by
    have := b.span
    unfold Within at hu hu'
    unfold normal at h₁
    split_ifs at h₁ <;> omega
  subst u'
  have h₂ := congrArg (fun a : Cell D => a.coord (other j)) he
  change (b.cell u v).coord (other j) = (b.cell u v').coord (other j) at h₂
  rw [b.tangent_coord _ hv,b.tangent_coord _ hv'] at h₂
  exact ⟨rfl,add_left_cancel ((flip_involutive _ _).injective h₂)⟩

theorem last_iff {u : ℤ} (v : ℤ) (hu : Within n u) :
    (D (b.cell u v).tile j).val ≤ (b.cell u v).coord j + 1 ↔ b.x + u = 0 := by
  rw [b.tile,b.normal_coord _ hu]
  have := b.upper
  unfold Within at hu
  unfold normal side
  split_ifs <;> omega

theorem tangent_inner (u : ℤ) {v : ℤ} (hv : Within n v) :
    (b.cell u v).coord (other j) + 1 < (D (b.cell u v).tile (other j)).val := by
  rw [b.tile,b.tangent_coord _ hv]
  exact (b.tangent_bound u hv).2

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal
end
