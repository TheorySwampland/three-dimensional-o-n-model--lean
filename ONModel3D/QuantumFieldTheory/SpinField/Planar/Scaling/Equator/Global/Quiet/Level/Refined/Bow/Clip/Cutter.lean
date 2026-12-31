module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Joint
import Mathlib.Tactic.Linarith

/-! Add the two cutting radii at each end to a list of the
original supporting circles. The added radii are separated from
each other and from every original radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Clip

open Metric Set Real
open Bow.Fan (RimSet)
open scoped Classical

abbrev CircleSet := Finset (ℂ × ℝ)

def circles (K : CircleSet) := ⋃ i ∈ K, sphere i.1 i.2

def extra (p q : ℂ) (a b : ℝ) : CircleSet :=
  ({p,q} : Finset ℂ) ×ˢ ({a,b} : Finset ℝ)

variable {p q : ℂ} {a b w C : ℝ} {i j : ℂ × ℝ}

theorem member :
    i ∈ extra p q a b ↔ (i.1 = p ∨ i.1 = q) ∧ (i.2 = a ∨ i.2 = b) := by
  simp [extra]

theorem apart (hd : w ≤ dist p q) (hg : b+w ≤ a)
    (hi : i ∈ extra p q a b) (hj : j ∈ extra p q a b) (hne : i ≠ j) :
    w ≤ dist i j := by
  obtain ⟨h₁,h₂⟩ := member.mp hi
  obtain ⟨h₃,h₄⟩ := member.mp hj
  rw [Prod.dist_eq]
  by_cases hm : i.1 = j.1
  · have hn : i.2 ≠ j.2 := fun he => hne (Prod.ext hm he)
    apply le_max_of_le_right
    rw [Real.dist_eq]
    rcases h₂ with he|he <;> rcases h₄ with hf|hf <;> rw [he,hf] at hn ⊢
    · exact (hn rfl).elim
    · exact (by linarith only [hg] : w ≤ a-b).trans (le_abs_self _)
    · exact (by linarith only [hg] : w ≤ -(b-a)).trans (neg_le_abs _)
    exact (hn rfl).elim
  apply le_max_of_le_left
  rcases h₁ with he|he <;> rcases h₃ with hf|hf <;> rw [he,hf] at hm ⊢
  · exact (hm rfl).elim
  · exact hd
  · rwa [dist_comm]
  exact (hm rfl).elim

structure Cutters (w : ℝ) (p q : ℂ) (a b : ℝ) : Prop where
  first : ‖p‖ ≤ 2
  last : ‖q‖ ≤ 2
  distance : w ≤ dist p q
  small : w ∈ Ioc (0:ℝ) (1/100)
  inner : w ≤ b
  gap : b+w ≤ a
  outer : a ≤ 3*w

theorem Cutters.bounds (h : Cutters w p q a b) (hi : i ∈ extra p q a b) :
    ‖i.1‖ ≤ 2 ∧ i.2 ∈ Icc w (3*w) := by
  obtain ⟨h₁,h₂⟩ := member.mp hi
  constructor
  · exact h₁.elim (fun he => he.symm ▸ h.first) (fun he => he.symm ▸ h.last)
  rcases h₂ with he|he
  · rw [he]
    exact ⟨by linarith only [h.inner,h.gap,h.small.1],h.outer⟩
  rw [he]
  exact ⟨h.inner,by linarith only [h.outer,h.gap,h.small.1]⟩

theorem Cutters.separate (h : Cutters w p q a b) (hi : 1/20 ≤ i.2)
    (hj : j ∈ extra p q a b) : w ≤ dist i j := by
  rw [Prod.dist_eq,Real.dist_eq]
  exact le_max_of_le_right ((show w ≤ i.2-j.2 by
    linarith only [hi,(h.bounds hj).2.2,h.small.2]).trans (le_abs_self _))

theorem Cutters.cube (h : Cutters w p q a b) : w^3 ≤ w := by
  have hh : w ≤ 1 := by linarith only [h.small.2]
  rw [show (3:ℕ) = 2+1 by decide,pow_succ]
  exact mul_le_of_le_one_left h.small.1.le (pow_le_one₀ h.small.1.le hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Clip
end
