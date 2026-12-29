module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Separate.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Square.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Entropy after measuring a collar of an arbitrary planar set

A roof at height sixteen cell lengths cuts off the inside. Its horizontal
projection remains close to the set, so the same grid controls both
classical terms in the amplitude bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Separate

open StatisticalMechanics UniqueCFT.Entropy
open Plane (layer place sample record)
open Prior (flat)
open Prior.Square (flat_disjoint cmi_swap Blocked)
open Arm.Opening.Guard (flat_mem flat_box place_mem shell mem_shell sheets)

variable {n k : ℕ} {l C K : ℝ} {a : Site} {Z A B : Finset Sweep.Site}


private theorem distance {x y : Sweep.Site} (h : ∀ j ∈ A,
    32*l ≤ |(y 0 : ℝ) - j 0| + |(y 1 : ℝ) - j 1|) (hx : x ∈ A) (hl : 1 ≤ l) :
    4*l < ‖place x - place y‖ := by
  have hu := Arm.Opening.Guard.planar_le (place y) (place x)
  rw [norm_sub_rev] at hu
  change |(y 0 : ℝ) - x 0| + |(y 1 : ℝ) - x 1| ≤ _ at hu
  linarith only [hu, h x hx, hl]

/-- A common allowance for a set on the central layer and for the
roof over that set. -/
def Room (n k : ℕ) (l : ℝ) (a : Site) (P : Finset Site) : Prop :=
  ∀ x ∈ P, ‖x‖ + 16*l ≤ n ∧ ‖x - a‖ ≤ k*l

theorem planar (ha₀ : a 0 = 0) (hb : Blocked n C) (hc : 0 ≤ C) (hl : 1 ≤ l)
    (hz : Z ⊆ layer n) (ha : A ⊆ layer n) (hb' : B ⊆ layer n)
    (haZ : Disjoint A Z) (hbZ : Disjoint B Z)
    (hA : Room n k l a (flat A))
    (hfar : ∀ y ∈ B, ∀ x ∈ A, 32*l ≤ |(y 0 : ℝ) - x 0| + |(y 1 : ℝ) - x 1|) :
    Prior.cmi (sample n) (flat Z) (flat A) (flat B) ≤ (columns k).card * C := by
  refine grid hb hc hl (flat_box hz) (flat_box ha) (flat_box hb')
    (sheets (n := n) (X := A) (ρ := 16*l) ?_)
    (flat_disjoint haZ) (flat_disjoint hbZ) ?_ (fun x h => (hA x h).1) (fun x h => (hA x h).2) ?_
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨i, _, rfl⟩ := flat_mem.mp hx
      exact Or.inl rfl
    obtain ⟨i, _, rfl⟩ := flat_mem.mp hx
    exact Or.inl rfl
  · intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := flat_mem.mp hx
    obtain ⟨j, hj, rfl⟩ := flat_mem.mp hy
    exact distance (hfar j hj) hi hl

  · intro x hx
    obtain ⟨i, _, rfl⟩ := flat_mem.mp hx
    rw [ha₀]
    change |((0 : ℤ) : ℝ) - ((0 : ℤ) : ℝ)| ≤ _
    rw [sub_self, abs_zero]
    linarith only [hl]

theorem upper (ha₀ : a 0 = 0) (hA' : A.Nonempty) (hb : Blocked n C) (hc : 0 ≤ C) (hl : 1 ≤ l)
    (hz : Z ⊆ layer n) (ha : A ⊆ layer n) (hb' : B ⊆ layer n)
    (haZ : Disjoint A Z) (hbZ : Disjoint B Z)
    (hA : Room n k l a (shell n A (16*l)))
    (hfar : ∀ y ∈ B, ∀ x ∈ A, 32*l ≤ |(y 0 : ℝ) - x 0| + |(y 1 : ℝ) - x 1|) :
    Prior.cmi (sample n) (flat Z) (flat A ∪ flat B) (shell n A (16*l)) ≤
      (columns k).card * C := by
  have time {S : Finset Sweep.Site} : Disjoint (shell n A (16*l)) (flat S) := by
    refine Finset.disjoint_left.mpr fun x hx hi => ?_
    obtain ⟨i, _, rfl⟩ := flat_mem.mp hi
    have h := (mem_shell.mp hx).2.1
    exact absurd h (show ¬(1 : ℤ) ≤ 0 by norm_num)
  rw [cmi_swap]
  refine grid hb hc hl (flat_box hz) (fun _ h => (mem_shell.mp h).1)
    (Finset.union_subset (flat_box ha) (flat_box hb'))
    (sheets (n := n) (X := A) (ρ := 16*l) ?_) time (Finset.disjoint_union_left.mpr ⟨flat_disjoint haZ, flat_disjoint hbZ⟩)
    ?_ (fun x h => (hA x h).1) (fun x h => (hA x h).2) ?_
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨i, _, rfl⟩ := flat_mem.mp hx
      exact Or.inl rfl
    exact Or.inr hx
  · intro x hx y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨i, hi, rfl⟩ := flat_mem.mp hy
      linarith only [Arm.Opening.Guard.shell_inner hx hi, hl]
    obtain ⟨i, hi, rfl⟩ := flat_mem.mp hy
    obtain ⟨j, hj, he⟩ := Arm.Opening.Guard.depth_attained (p := i 0) (q := i 1) hA'
    have hd := hfar i hi j hj
    rw [← he] at hd
    have h := Arm.Opening.Guard.shell_outer hx (i := i) (by linarith only [hd])
    linarith only [hl, h]
  · intro x hx
    rw [ha₀, Int.cast_zero, sub_zero]
    obtain ⟨_, h₀, h⟩ := mem_shell.mp hx
    have ht : (1:ℝ) ≤ x 0 := by exact_mod_cast h₀
    rw [abs_of_nonneg (zero_le_one.trans ht)]
    have h' := (abs_le.mp h).2
    unfold Arm.Opening.Guard.rise at h'
    linarith only [h', hl, Arm.Opening.Guard.depth_nonneg A (x 1) (x 2)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Separate
end
