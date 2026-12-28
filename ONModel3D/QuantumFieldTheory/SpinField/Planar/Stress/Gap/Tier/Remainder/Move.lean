module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Diagonal
public import Mathlib.Tactic.Module

/-! # Local transfer of two reflected entries and propagation along a segment -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open Grading (Action Form)
open scoped Topology InnerProductSpace

namespace Jet

open Grading.Shift

variable {E : Type} [AddCommGroup E] [Module ℝ E]
    {T U : Module.End ℝ E} {x y : E} {V : Submodule ℝ E}

/-- The second argument of `F` is already reflected. -/
def Advance (F : Space → Form E) (z w : Space) (T U : Module.End ℝ E)
    (t : ℝ) (x y : E) : Prop :=
  Tendsto (fun n => F z (trunc (t • T) n x) (trunc (t • U) n y)) atTop (𝓝 (F w x y))

/-- Joint Taylor transfer on cyclic descendants of the two initial vectors. -/
structure Moves (V : Submodule ℝ E) (F : Space → Form E) (a : Space)
    (L : Space → Module.End ℝ E) : Prop where
  stable : ∀ u, ∀ x ∈ V, L u x ∈ V
  continuous : ∀ x ∈ V, ∀ y ∈ V, ∀ z ≠ 0, ContinuousAt (fun w => F w x y) z
  move : ∀ x ∈ V, ∀ y ∈ V, ∀ (u v z : Space), z ≠ 0 →
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ b ∈ orbit (L u) x, ∀ d ∈ orbit (L v) y,
      Advance F z (z + t • u + t • turn a v) (L u) (L v) t b d

abbrev Segment := Icc (0:ℝ) 1

def start : Segment := ⟨0,le_rfl,zero_le_one⟩

def finish : Segment := ⟨1,zero_le_one,le_rfl⟩

theorem propagate {D : Type*} (f : Segment → D → ℝ)
    (hc : ∀ x, Continuous (fun s => f s x))
    (hm : ∀ s, ∀ᶠ t in 𝓝 s, ∀ x, ∃ y : ℕ → D,
      Tendsto (fun n => f s (y n)) atTop (𝓝 (f t x)))
    (h₀ : ∀ x, 0 ≤ f start x) (x : D) : 0 ≤ f finish x := by
  let U := {s : Segment | ∀ y, 0 ≤ f s y}
  have hcl : IsClosed U := by
    have he : U = ⋂ y, {s | 0 ≤ f s y} := by ext; simp [U]
    rw [he]
    exact isClosed_iInter fun y => isClosed_le continuous_const (hc y)
  have ho : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr fun s hs => ?_
    filter_upwards [hm s] with t ht
    intro y
    obtain ⟨z,hz⟩ := ht y
    exact ge_of_tendsto hz (.of_forall fun n => hs (z n))
  have he := IsClopen.eq_univ (show IsClopen U from ⟨hcl,ho⟩) ⟨start,h₀⟩
  exact (show finish ∈ U by rw [he]; exact mem_univ _) x

def tip (a x : Space) (t : Segment) : Space :=
  (1/2 : ℝ) • a + (t:ℝ) • (x - (1/2 : ℝ) • a)

def point (a x y : Space) (t : Segment) : Space := tip a x t + turn a (tip a y t)

theorem tip_pos {a x : Space} (ha : ‖a‖ = 1) (hx : 0 < ⟪a,x⟫_ℝ)
    (t : Segment) : 0 < ⟪a,tip a x t⟫_ℝ := by
  rw [tip, inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_sub_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, ha]
  rcases t.property.1.eq_or_lt with ht|ht
  · rw [← ht]
    norm_num
  · nlinarith [t.property.2]

theorem point_ne {a x y : Space} (ha : ‖a‖ = 1) (hx : 0 < ⟪a,x⟫_ℝ)
    (hy : 0 < ⟪a,y⟫_ℝ) (t : Segment) : point a x y t ≠ 0 := by
  have h : 0 < ⟪a,point a x y t⟫_ℝ := by
    rw [point, inner_add_right, inner_turn_self ha]
    exact add_pos (tip_pos ha hx t) (tip_pos ha hy t)
  intro he
  rw [he,inner_zero_right] at h
  exact lt_irrefl _ h

theorem point_start {a : Space} (ha : ‖a‖ = 1) (x y : Space) :
    point a x y start = a := by
  have he : turn a a = a := by
    rw [turn_formula ha, real_inner_self_eq_norm_sq, ha]
    simp
  simp only [point, tip, start, zero_smul, add_zero, map_smul, he]
  module

theorem point_finish (a x y : Space) : point a x y finish = x + turn a y := by
  simp [point, tip, finish]

theorem point_step (a x y : Space) (s t : Segment) :
    point a x y t =
      point a x y s + ((t:ℝ)-s) • (x - (1/2:ℝ) • a) +
        ((t:ℝ)-s) • turn a (y - (1/2:ℝ) • a) := by
  simp only [point,tip,map_add,map_smul,map_sub]
  module

end Jet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
