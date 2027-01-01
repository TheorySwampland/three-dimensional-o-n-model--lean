module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Packet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! When the band is inactive the two support signs agree. Inside the band the ordinate and half-plane decide the shoulder. -/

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

theorem outside_band (v : Sites g r) (hb : 0 < b) (hu : 0 < U)
    (hz : ¬ |Stack.level g r z| ≤ 2*b*|ordinate g r z|) {j : ℝ} (hj : |j| ≤ b) (s : ℝ) :
    z ∉ probe g r b U ∧ (z ∈ stage g r b U s ↔ z ∈ K g r j) := by
  have hq {i : ℝ} (hi : |i| ≤ b) :
      |2*i*ordinate g r z| ≤ 2*b*|ordinate g r z| := by
    rw [abs_mul,abs_mul,abs_of_pos two_pos]
    gcongr
  have h₀ := abs_le.mp (hq (i := b) (abs_of_pos hb).le)
  have h₁ := abs_le.mp (hq (i := -b) (by rw [abs_neg,abs_of_pos hb]))
  have h₂ := abs_le.mp (hq hj)
  rcases lt_abs.mp (lt_of_not_ge hz) with h|h
  · have hn : z ∉ last g r b U := by
      rw [mem_last v.pos v.start,not_lt]
      exact max_le (h₀.2.trans h.le) ((min_le_left ..).trans
        (le_trans (by positivity : 0 ≤ 2*b*|ordinate g r z|) h.le))
    refine ⟨fun he => ?_,iff_of_false (fun he => hn (stage_sub _ _ _ _ _ he)) ?_⟩
    · have hi := (mem_shifted v.pos v.start).mp he.1
      linarith only [hi,h₁.2,h,mul_pos hb hu]
    rw [mem_K v.pos v.start,not_lt]
    exact h₂.2.trans h.le
  have hl : z ∈ last g r b U := Or.inl ((mem_K v.pos v.start).mpr (by linarith only [h,h₀.1]))
  exact ⟨fun he => he.2 (subset_closure hl),
    iff_of_true (Or.inl ⟨(mem_K v.pos v.start).mpr (by linarith only [h,h₁.1]),hl⟩)
      ((mem_K v.pos v.start).mpr (by linarith only [h,h₂.1]))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
end
