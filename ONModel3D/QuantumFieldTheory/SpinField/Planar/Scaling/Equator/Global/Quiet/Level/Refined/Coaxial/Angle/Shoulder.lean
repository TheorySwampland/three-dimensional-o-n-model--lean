module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Angle.Sign
import Mathlib.Tactic.Linarith

/-! Resolve the stage at the ends of the angular interval, including the change of reference at either pole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial

open Metric Real Set Biarc
open Bow.Fan (Chart Sweep Wide radialSize)
open Latitude (widths belt)
open Refined.Stack
open Stack.Portal (place Rigid)
open scoped RealInnerProductSpace

variable {E C β θ a b U u s t ε r χ : ℝ} {g : Chart} {X Y : ℝ → Set ℂ}
    {Q : ℝ → Rigid} {T V M N : ℝ → ℝ} {z : ℂ}

open scoped Classical

theorem shoulder_high (v : Sites g r) (hb : 0 < b) (hu : 0 < U)
    (hz : 0 < ordinate g r z) (s : ℝ) :
    z ∉ probe g r b U ∧ (z ∈ stage g r b U s ↔
      if z ∈ half g r s then z ∈ K g r b else z ∈ K g r (-b)) := by
  have hp := mul_pos hb hz
  have hv : z ∈ last g r b U ↔ z ∈ K g r b := by
    rw [mem_last v.pos v.start,mem_K v.pos v.start,max_eq_left
      ((min_le_left ..).trans (by linarith only [hp]))]
  constructor
  · intro he
    have hi := (mem_shifted v.pos v.start).mp he.1
    exact he.2 (subset_closure (hv.mpr ((mem_K v.pos v.start).mpr
      (by linarith only [hi,hp,mul_pos hb hu]))))
  rw [Stack.stage,Stack.first,mem_union,mem_inter_iff,mem_inter_iff,hv]
  have hk : z ∈ K g r (-b) → z ∈ K g r b := by
    rw [mem_K v.pos v.start,mem_K v.pos v.start]
    intro h
    linarith only [h,hp]
  split <;> tauto

theorem shoulder_low (v : Sites g r) (hb : 0 < b)
    (hz : ordinate g r z ∈ Icc (-U) 0) (s : ℝ) :
    z ∉ probe g r b U ∧ (z ∈ stage g r b U s ↔ z ∈ K g r 0) := by
  have hp := mul_nonpos_of_nonneg_of_nonpos hb.le hz.2
  have hn := mul_nonneg hb.le (show 0 ≤ ordinate g r z + U by linarith only [hz.1])
  have hv : z ∈ last g r b U ↔ Stack.level g r z < 0 := by
    rw [mem_last v.pos v.start,min_eq_left (by linarith only [hn]),
      max_eq_right (by linarith only [hp])]
  constructor
  · intro he
    have hi := (mem_shifted v.pos v.start).mp he.1
    exact he.2 (subset_closure (hv.mpr (by linarith only [hi,hn])))
  rw [mem_K v.pos v.start,mul_zero,zero_mul]
  refine ⟨fun hi => hv.mp (stage_sub _ _ _ _ _ hi),fun hi => Or.inl ⟨?_,hv.mpr hi⟩⟩
  exact (mem_K v.pos v.start).mpr (by linarith only [hi,hp])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
end
