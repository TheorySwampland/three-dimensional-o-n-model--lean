module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Axis
import Mathlib.Tactic.FinCases

/-! A rectangular surface is assembled from a finite set of tiles.
Opposite faces can be paired in an arbitrary permutation, preserving
the transverse length and optionally reversing the transverse index.
In particular the second sheet of a reflected double may use the
opposite orientation on both axes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal

open StatisticalMechanics PhaseDiagram

abbrev Shape (I : Type) := I → Fin 2 → ℕ+

variable {I : Type} {D : Shape I}

structure Cell (D : Shape I) where
  tile : I
  coord : Fin 2 → ℤ
  valid : ∀ j, 0 ≤ coord j ∧ coord j < (D tile j).val
  deriving DecidableEq

@[ext]
theorem Cell.ext {x y : Cell D} (h : x.tile = y.tile) (hc : ∀ j, x.coord j = y.coord j) :
    x = y := by
  cases x
  cases y
  congr 1
  exact funext hc

abbrev Sheet (D : Shape I) (i : I) :=
  ZMod (D i 0).val × ZMod (D i 1).val

def Cell.ofSheet (i : I) (x : Sheet D i) : Cell D where
  tile := i
  coord := ![(x.1.val:ℤ),(x.2.val:ℤ)]
  valid j := by
    fin_cases j
    · exact ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr (ZMod.val_lt x.1)⟩
    exact ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr (ZMod.val_lt x.2)⟩

def sheetEquiv (D : Shape I) : (Σ i, Sheet D i) ≃ Cell D where
  toFun x := .ofSheet x.1 x.2
  invFun x := ⟨x.tile,(x.coord 0,x.coord 1)⟩
  left_inv := by
    rintro ⟨i,x,y⟩
    change Sigma.mk (β := Sheet D) i ((x.val:ℤ),(y.val:ℤ)) = ⟨i,x,y⟩
    simp
  right_inv x := by
    refine Cell.ext rfl fun j => ?_
    have hv (a : Fin 2) : ((x.coord a : ZMod (D x.tile a).val).val:ℤ) = x.coord a :=
      (ZMod.val_intCast _).trans (Int.emod_eq_of_lt (x.valid a).1 (x.valid a).2)
    fin_cases j
    · exact hv 0
    exact hv 1

instance [Fintype I] : Fintype (Cell D) := Fintype.ofEquiv _ (sheetEquiv D)

def flip (b : Bool) (n : ℕ) (z : ℤ) : ℤ :=
  if b then (n:ℤ)-1-z else z

theorem flip_valid {n : ℕ} {z : ℤ} (b : Bool) (hz : 0 ≤ z ∧ z < n) :
    0 ≤ flip b n z ∧ flip b n z < n := by
  unfold flip
  split_ifs <;> omega

theorem flip_involutive (b : Bool) (n : ℕ) :
    Function.Involutive (flip b n) := by
  intro z
  cases b <;> simp [flip]

structure Gluing (D : Shape I) where
  across : Fin 2 → Equiv.Perm I
  reflect : Fin 2 → I → Bool
  width : ∀ j i k, k ≠ j → D (across j i) k = D i k

namespace Gluing

def flat (D : Shape I) : Gluing D :=
  ⟨fun _ => Equiv.refl I,fun _ _ => false,fun _ _ _ _ => rfl⟩

variable (s : Gluing D)

/-- Cross the positive face, landing at coordinate zero of the adjoining tile. -/
def cross (j : Fin 2) (x : Cell D) : Cell D where
  tile := s.across j x.tile
  coord k := if k = j then 0 else flip (s.reflect j x.tile) (D x.tile k).val (x.coord k)
  valid k := by
    by_cases hk : k = j
    · simp only [ite_eq_left hk]
      exact ⟨le_rfl,Int.ofNat_lt.mpr (D _ k).property⟩
    rw [ite_eq_right hk,s.width j x.tile k hk]
    exact flip_valid _ (x.valid k)

def step (j : Fin 2) (x : Cell D) : Cell D :=
  if h : x.coord j + 1 < (D x.tile j).val then
    ⟨x.tile,Function.update x.coord j (x.coord j + 1),by
      intro k
      by_cases hk : k = j
      · subst k
        rw [Function.update_self]
        exact ⟨add_nonneg (x.valid j).1 zero_le_one,h⟩
      rw [Function.update_of_ne hk]
      exact x.valid k⟩
  else s.cross j x

theorem step_inner {x : Cell D} {j : Fin 2} (h : x.coord j + 1 < (D x.tile j).val) :
    (s.step j x).tile = x.tile ∧
    (s.step j x).coord = Function.update x.coord j (x.coord j + 1) := by
  unfold step
  rw [dite_eq_left h]
  exact ⟨rfl,rfl⟩

theorem step_outer {x : Cell D} {j : Fin 2} (h : (D x.tile j).val ≤ x.coord j + 1) :
    s.step j x = s.cross j x := by
  unfold step
  rw [dite_eq_right (not_lt.mpr h)]

theorem step_zero {x : Cell D} {j : Fin 2} :
    (s.step j x).coord j = 0 ↔ (D x.tile j).val ≤ x.coord j + 1 := by
  by_cases h : x.coord j + 1 < (D x.tile j).val
  · rw [(s.step_inner h).2,Function.update_self]
    have := (x.valid j).1
    omega
  rw [s.step_outer (le_of_not_gt h)]
  simp [cross,le_of_not_gt h]

theorem step_injective (j : Fin 2) : Function.Injective (s.step j) := by
  intro x y hxy
  have he := congrArg Cell.tile hxy
  have hc (k : Fin 2) := congrArg (fun z => z.coord k) hxy
  have hz : (D x.tile j).val ≤ x.coord j + 1 ↔ (D y.tile j).val ≤ y.coord j + 1 := by
    rw [← s.step_zero,← s.step_zero,hxy]
  by_cases h : (D x.tile j).val ≤ x.coord j + 1
  · have h' := hz.mp h
    rw [s.step_outer h,s.step_outer h'] at he
    have hi : x.tile = y.tile := (s.across j).injective he
    refine Cell.ext hi fun k => ?_
    by_cases hk : k = j
    · subst k
      have h₁ := (x.valid j).2
      have h₂ := (y.valid j).2
      rw [hi] at h h₁
      omega
    have he' := hc k
    rw [s.step_outer h,s.step_outer h'] at he'
    simp only [cross,ite_eq_right hk,hi] at he'
    exact (flip_involutive _ _).injective he'
  obtain ⟨hx,hx'⟩ := s.step_inner (lt_of_not_ge h)
  obtain ⟨hy,hy'⟩ := s.step_inner (lt_of_not_ge (mt hz.mpr h))
  refine Cell.ext (hx.symm.trans (he.trans hy)) fun k => ?_
  have he' := hc k
  change (s.step j x).coord k = (s.step j y).coord k at he'
  rw [hx',hy'] at he'
  by_cases hk : k = j
  · subst k
    rwa [Function.update_self,Function.update_self,add_left_inj] at he'
  rwa [Function.update_of_ne hk,Function.update_of_ne hk] at he'

end Gluing

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal
end
