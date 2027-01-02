module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Swap.Footprint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The radial strip detects the entire collar even on a chart containing the pole. The clipped extremes cannot belong to a crossing window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Swap

open Set Metric Filter
open Corner (circle)
open Cap.Window (ring)
open scoped Topology

variable {c z x y : ℂ} {b i o r s : ℝ} {A B : Set ℂ}

local notation "φ" => circle c b
local notation "T" => ring c i o

open Refined.Cell (envelope)
open Refined.Section (Axis axis_norm)
open Refined.Congruence (Pencil)

variable {d e : ℂ} {t a : ℝ} {σ : Bool}

theorem radial (hn : Narrow b i o) (h : i < label c b σ 0 z)
    (h' : label c b σ 0 z < o) : z ∈ T := by
  have hl : lower b < i := by unfold lower; linarith only [hn.positive,hn.left]
  have hu : o < upper b := by unfold upper; linarith only [hn.positive,hn.right]
  rw [label,lt_max_iff,or_iff_right hl.not_gt,lt_min_iff] at h
  rw [label,max_lt_iff,min_lt_iff,or_iff_right hu.not_gt] at h'
  have he : ¬(σ = true ∧ z = c) := by
    intro he
    have hh := h'.2
    rw [raw,ite_eq_left he] at hh
    exact hu.not_gt hh
  have hm : move c b σ z ∈ T := by
    have h₁ := h.2
    have h₂ := h'.2
    rw [raw,ite_eq_right he,central] at h₁ h₂
    exact (annulus_mem hn.inside).mpr ⟨h₁,h₂⟩
  cases σ
  · exact hm
  have hh := hn.image_mem hm
  change circle c b (circle c b z) ∈ T at hh
  rwa [Disk.circle_twice c hn.positive] at hh

theorem straddle (hn : Narrow b i o) (hx : x ∈ T) (hy : y ∈ T)
    (hx' : x ∈ ball c b) (hy' : y ∉ ball c b) (σ : Bool) :
    (label c b σ 0 x ≤ b ∧ b ≤ label c b σ 0 y) ∨
    (label c b σ 0 y ≤ b ∧ b ≤ label c b σ 0 x) := by
  rw [hn.actual hx (.inl rfl),hn.actual hy (.inl rfl),central]
  have h₁ := mem_ball.mp hx'
  have h₂ := le_of_not_gt (mt mem_ball.mpr hy')
  cases σ
  · exact Or.inl ⟨h₁.le,h₂⟩
  have hb := hn.positive
  have hp := hn.inside.trans ((annulus_mem hn.inside).mp hx).1
  right
  change dist (φ y) c ≤ b ∧ b ≤ dist (φ x) c
  rw [distance,distance,div_le_iff₀ (hb.trans_le h₂),le_div_iff₀ hp,sq]
  exact ⟨mul_le_mul_of_nonneg_left h₂ hb.le,mul_le_mul_of_nonneg_left h₁.le hb.le⟩

structure Clear (b i o s : ℝ) : Prop where
  left : 36*s < b-i
  right : 36*s < o-b

theorem inset (hn : Narrow b i o) (ha : Clear b i o s)
    (hx : x ∈ T) (hy : y ∈ T) (hx' : x ∈ ball c b) (hy' : y ∉ ball c b)
    (h₁ : |label c b σ 0 z - label c b σ 0 x| ≤ 4*s)
    (h₂ : |label c b σ 0 z - label c b σ 0 y| ≤ 4*s) : z ∈ T := by
  have h₃ := abs_le.mp h₁
  have h₄ := abs_le.mp h₂
  rcases straddle hn hx hy hx' hy' σ with h|h <;>
    apply radial (σ := σ) hn <;>
    linarith only [ha.left,ha.right,h.1,h.2,h₃,h₄]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Swap
end
