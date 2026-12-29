module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Recovery.Scale
import Mathlib.Tactic.Linarith

/-! # Endpoint cost of translating a finite interval -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Recovery

open Filter MeasureTheory
open scoped Topology
open Set

variable {f : ℝ → ℝ} {a b K τ : ℝ}

private theorem floor_integral (hi : ∀ u v, IntervalIntegrable f volume u v)
    (hf : ∀ s, -K ≤ f s) (hab : a ≤ b) :
    (b-a)*(-K) ≤ ∫ x in a..b, f x := by
  have h := intervalIntegral.integral_mono_on hab
    (intervalIntegrable_const (c := -K)) (hi a b) (fun s _ => hf s)
  simpa only [intervalIntegral.integral_const,smul_eq_mul] using h

private theorem extend (hi : ∀ u v, IntervalIntegrable f volume u v)
    (hf : ∀ s, -K ≤ f s) {u v : ℝ} (hu : u ≤ a) (hv : b ≤ v) :
    (∫ x in a..b, f x) - K*((a-u)+(v-b)) ≤ ∫ x in u..v, f x := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi u b) (hi b v),
    ← intervalIntegral.integral_add_adjacent_intervals (hi u a) (hi a b)]
  linarith only [floor_integral hi hf hu,floor_integral hi hf hv]

theorem bracket (hτ : 0 < τ) (hi : ∀ u v, IntervalIntegrable f volume u v)
    (_hK : 0 ≤ K) (hf : ∀ s, -K ≤ f s) (_hab : a ≤ b)
    (s : ℝ) (hs : s ∈ Ioc (-1:ℝ) 1) :
    (∫ x in a..b, f x) - 2*K*τ ≤ (∫ x in (a-τ)..(b+τ), f (x+τ*s)) ∧
    (2*τ ≤ b-a → (∫ x in (a+τ)..(b-τ), f (x+τ*s)) ≤ (∫ x in a..b, f x) + 2*K*τ) := by
  have hl : -τ ≤ τ*s := by linarith only [mul_le_mul_of_nonneg_left hs.1.le hτ.le]
  have hu : τ*s ≤ τ := mul_le_of_le_one_right hτ.le hs.2
  rw [intervalIntegral.integral_comp_add_right,intervalIntegral.integral_comp_add_right]
  constructor
  · refine le_trans (le_of_eq ?_) (extend hi hf (a := a) (b := b) (by linarith) (by linarith))
    ring
  intro _
  have hx := extend hi hf (a := a+τ+τ*s) (b := b-τ+τ*s)
    (u := a) (v := b) (by linarith) (by linarith)
  linarith only [hx]

theorem short (hi : ∀ u v, IntervalIntegrable f volume u v) (hK : 0 ≤ K)
    (hf : ∀ s, -K ≤ f s) (hab : a ≤ b) (h : b-a ≤ 2*τ) :
    -(2*K*τ) ≤ ∫ x in a..b, f x := by
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_left h hK]) (floor_integral hi hf hab)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Recovery
end
