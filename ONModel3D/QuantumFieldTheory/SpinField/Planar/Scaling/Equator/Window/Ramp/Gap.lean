module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Table
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Linarith

/-! The two child gaps retain only finite true-spin regions.
The rectangular record may cross any of the separating surfaces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp

open MeasureTheory StatisticalMechanics UniqueCFT.Entropy Finset
open Stress.Fixed.Construction.Displacement.Report

def ball (c : Site) (r : ℕ) (a : ℝ) := move c (box ⌊a * r⌋₊)

variable {c : Site} {r : ℕ} {J : Finset Site}

theorem ball_mono {a b : ℝ} (hab : a ≤ b) : ball c r a ⊆ ball c r b := by
  unfold ball move
  rw [map_subset_map]
  exact (monotone_nat_of_le_succ PhaseDiagram.Pressure.box_succ)
    (Nat.floor_mono (mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg _)))

structure Gap (c : Site) (r : ℕ) (J : Finset Site) where
  a : ℝ
  b : ℝ
  one : 1 ≤ a
  lt : a < b
  two : b ≤ 2
  P : Finset Site
  Q : Finset Site
  inside : P ⊆ ball c r a
  outside : Disjoint Q (ball c r b)
  left_free : Disjoint P J
  right_free : Disjoint Q J

namespace Gap

variable (g : Gap c r J)

def width := g.b - g.a
def low := g.a + g.width / 8
def high := g.b - g.width / 8
def band := ball c r g.b \ ball c r g.a
def middle := ball c r g.high \ ball c r g.low

theorem width_pos : 0 < g.width := sub_pos.mpr g.lt
theorem first : g.a < g.low := lt_add_of_pos_right _ (div_pos g.width_pos (by norm_num))
theorem second : g.low < g.high := by unfold low high width; linarith [g.lt]
theorem third : g.high < g.b := sub_lt_self _ (div_pos g.width_pos (by norm_num))

/-- The outer wing covers the original outer test and the entire
relevant annulus except for sites already known from the record. -/
def left : Gap c r J where
  a := g.a
  b := g.low
  one := g.one
  lt := g.first
  two := g.second.le.trans (g.third.le.trans g.two)
  P := g.P
  Q := g.Q ∪ ((ball c r g.b \ ball c r g.low) \ J)
  inside := g.inside
  outside := disjoint_union_left.mpr
    ⟨g.outside.mono_right (ball_mono (g.second.le.trans g.third.le)),
      sdiff_disjoint.mono_left sdiff_subset⟩
  left_free := g.left_free
  right_free := disjoint_union_left.mpr ⟨g.right_free, sdiff_disjoint⟩

def right : Gap c r J where
  a := g.high
  b := g.b
  one := g.one.trans (g.first.le.trans g.second.le)
  lt := g.third
  two := g.two
  P := ball c r g.high \ J
  Q := g.Q
  inside := sdiff_subset
  outside := g.outside
  left_free := sdiff_disjoint
  right_free := g.right_free

theorem left_width : g.left.width = g.width / 8 := by
  change g.a + g.width / 8 - g.a = _
  ring

theorem right_width : g.right.width = g.width / 8 := by
  change g.b - (g.b - g.width / 8) = _
  ring

theorem apart : Disjoint g.P g.Q :=
  (g.outside.mono_right (g.inside.trans (ball_mono g.lt.le))).symm

theorem side : Disjoint g.left.band g.right.band := by
  exact disjoint_sdiff.mono_left (sdiff_subset.trans (ball_mono g.second.le))

theorem middle_band : g.middle ⊆ g.band := by
  exact sdiff_subset_sdiff (ball_mono g.third.le) (ball_mono g.first.le)

theorem near : g.middle ∪ g.left.band ⊆ J ∪ g.right.P := by
  change _ ⊆ J ∪ (ball c r g.high \ J)
  rw [union_sdiff_self_eq_union]
  exact (union_subset sdiff_subset (sdiff_subset.trans (ball_mono g.second.le))).trans
    subset_union_right

theorem far : g.middle ∪ g.Q ⊆ J ∪ g.left.Q := by
  intro i hi
  rcases mem_union.mp hi with hm|hq
  · by_cases hj : i ∈ J
    · exact mem_union_left _ hj
    obtain ⟨hx, hy⟩ := mem_sdiff.mp hm
    exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨ball_mono g.third.le hx, hy⟩, hj⟩))
  · exact mem_union_right _ (mem_union_left _ hq)

theorem middle_inner : Disjoint g.P g.middle :=
  disjoint_sdiff.mono_left (g.inside.trans (ball_mono g.first.le))

theorem middle_outer : Disjoint g.Q g.middle :=
  g.outside.mono_right (sdiff_subset.trans (ball_mono g.third.le))

end Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp
end
