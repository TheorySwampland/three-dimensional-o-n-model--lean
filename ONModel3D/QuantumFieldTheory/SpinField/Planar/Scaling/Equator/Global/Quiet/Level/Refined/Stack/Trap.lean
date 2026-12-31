module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Band
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The two supporting disks dominate the changes with the correct orientations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack

open Set Metric Real
open Bow.Fan (Chart Rim Wide Sweep)
open Latitude (widths belt)
open scoped ComplexConjugate

variable {g : Chart} {r b β θ : ℝ}
    {C U : ℝ} {z : ℂ} {X Y : ℝ → Set ℂ}

open Bow.Fan (reach side direction)
open scoped RealInnerProductSpace


variable {A B : Set ℂ}

structure Trapped (D E F A B : Set ℂ) : Prop where
  lower : D ⊆ A ∩ B
  upper : A ∪ B ⊆ E ∪ F
  plus : A \ B ⊆ E
  minus : B ∩ E ⊆ A

namespace Band

variable (v : Sites g r) (h : Band g r b U A B) (hb : 0 < b)
include v h hb

theorem positive (hz : z ∈ contested g r A B) (he : 0 < ordinate g r z) :
    z ∈ last g r b U ∧ z ∉ first g r b U := by
  have hh := (h.restricted z hz).2.2
  rw [abs_of_pos he] at hh
  refine ⟨.inl ((mem_K v.pos v.start).mpr ?_),fun ht => ?_⟩
  · linarith only [(abs_lt.mp hh).2,mul_pos hb he]
  linarith only [(abs_lt.mp hh).1,mul_pos hb he,(mem_K v.pos v.start).mp ht.1]

theorem negative (hz : z ∈ contested g r A B) (he : ordinate g r z ≤ 0) :
    z ∈ shifted g r (-b) U ∧ z ∉ last g r b U := by
  obtain ⟨_,hh,ht⟩ := h.restricted z hz
  rw [abs_of_nonpos he] at hh ht
  have h₁ := mul_le_mul_of_nonneg_left hh hb.le
  have h₂ := mul_nonpos_of_nonneg_of_nonpos hb.le he
  rw [mem_shifted v.pos v.start,mem_last v.pos v.start,not_lt,max_le_iff]
  refine ⟨?_,?_,min_le_of_right_le ?_⟩
  · linarith only [(abs_lt.mp ht).2,h₁]
  · linarith only [(abs_lt.mp ht).1,h₂]
  linarith only [(abs_lt.mp ht).1,h₁]

theorem trapped : Trapped (first g r b U) (last g r b U) (shifted g r (-b) U) A B := by
  have h₀ : ∀ z ∈ A \ B, z ∈ contested g r A B := by
    simp only [contested,differs,mem_union,Set.mem_sdiff]
    tauto
  have h₁ : ∀ z ∈ B \ A, z ∈ contested g r A B := by
    simp only [contested,differs,mem_union,Set.mem_sdiff]
    tauto
  refine ⟨?_,?_,fun z hz => (h.positive v hb (h₀ z hz) (h.first_side z hz)).1,?_⟩
  · intro z hz
    have hc := first_inside v.pos v.start hz
    by_contra hn
    have hd : z ∈ contested g r A B := by
      simp only [contested,differs,mem_union,Set.mem_sdiff,mem_inter_iff] at hn ⊢
      tauto
    rcases lt_or_ge 0 (ordinate g r z) with ht|ht
    · exact (h.positive v hb hd ht).2 hz
    exact (h.negative v hb hd ht).2 hz.2
  · intro z hz
    by_cases hd : z ∈ contested g r A B
    · rcases lt_or_ge 0 (ordinate g r z) with ht|ht
      · exact .inl (h.positive v hb hd ht).1
      exact .inr (h.negative v hb hd ht).1
    have hi : z ∈ g.disk r := by
      simp only [contested,differs,mem_union,Set.mem_sdiff] at hd hz
      tauto
    rcases le_total 0 (ordinate g r z + U) with he|he
    · exact .inl (.inr ⟨hi,(mem_shifted v.pos v.start).mpr
        (((mem_disk v.pos).mp hi).trans_le (mul_nonneg (by positivity) he))⟩)
    exact .inr ((mem_shifted v.pos v.start).mpr (((mem_disk v.pos).mp hi).trans_le
      (mul_nonneg_of_nonpos_of_nonpos (by linarith only [hb]) he)))
  intro z hz
  by_contra hn
  exact (h.negative v hb (h₁ z ⟨hz.1,hn⟩) (h.last_side z ⟨hz.1,hn⟩)).2 hz.2

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack
