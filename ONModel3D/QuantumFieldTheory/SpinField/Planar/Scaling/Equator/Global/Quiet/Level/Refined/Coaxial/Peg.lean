module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Sample
import Mathlib.Tactic.Linarith

/-! The two choices of shoulder are distinct and the marker satisfies the sampling estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial

open Metric Real Set Biarc
open Bow.Fan (Chart Sweep Wide radialSize)
open Latitude (widths belt)
open Stack.Portal (Tight pitch View Exact)
open scoped RealInnerProductSpace


open Stack.Portal (Rigid)
open Refined.Stack (Local stage probe)

variable {a b u U s t θ r w C E β ε : ℝ} {X Y : ℝ → Set ℂ}
    {g : Chart} {Q : ℝ → Rigid} {T V M N : ℝ → ℝ} {x : Space} {z : ℂ}


theorem leading (s a b : ℝ) : Allowed b (lead s a b) := by
  rw [lead]
  split
  · exact Or.inl rfl
  exact Or.inr (Or.inl rfl)

theorem trailing (t a b : ℝ) : Allowed b (trail t a b) := by
  rw [trail]
  split
  · exact Or.inl rfl
  exact Or.inr (Or.inr rfl)

theorem Allowed.bound {c : ℝ} (h : Allowed b c) (hb : 0 < b) : |c| ≤ b := by
  rcases h with rfl|rfl|rfl
  · rw [abs_zero]
    exact hb.le
  · exact (abs_of_pos hb).le
  rw [abs_neg,abs_of_pos hb]

namespace Design

variable (d : Design a b U u s t)
include d

theorem distinct : lead s a b ≠ trail t a b := by
  unfold lead trail
  split_ifs with hl hr hr
  · linarith only [hl,hr,d.narrow,d.chord.2,pi_gt_three]
  all_goals linarith only [d.active]

theorem marker_sine : |sin (angle s a)| ≤ 100*u := by
  rcases d.close with h|h
  · apply abs_sin_le_abs.trans
    unfold angle
    exact abs_le.mpr (by constructor <;> linarith only [d.first,d.chord.1,d.small,h,d.mono])
  rw [← sin_pi_sub]
  apply abs_sin_le_abs.trans
  unfold angle
  exact abs_le.mpr (by constructor <;> linarith only [d.chord.1,d.small,h,d.mono,d.last])

theorem sample (hC : 1 ≤ C) (hs : Sweep C β X Y g) (hw : Wide θ g) :
    Stack.Sampling (252*C) g u (lead s a b) (marker g s a b) := by
  have hi := (leading s a b).bound d.active
  exact Stack.sampling hs hw hC
    (hi.trans (by linarith only [d.chord.2,d.thin,d.active]))
    (hi.trans (by linarith only [d.small,d.thin,d.active])) d.marker_sine

theorem size_range : u ∈ Ioc (0:ℝ) 10 :=
  ⟨d.lower.trans_le d.range.1,by linarith only [d.range.2,pi_lt_four]⟩

theorem width_range {δ : ℝ} (ha : a ≤ δ) : a ∈ Ioc (0:ℝ) (min u δ) :=
  ⟨d.chord.1,le_min (by linarith only [d.chord.1,d.small]) ha⟩

end Design

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
