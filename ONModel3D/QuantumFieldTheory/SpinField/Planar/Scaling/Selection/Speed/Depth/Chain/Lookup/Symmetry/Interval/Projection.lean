module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Tolerance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Segment
import Mathlib.Tactic.Linarith

/-! A scalar reading needs a square-mean bound only on the tested
pairs. Keep the Lipschitz estimate on the entire real interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval

open Reference MeasureTheory Critical
open Recovery.Letter.Restart.Symmetry (Group3)
open UniqueCFT.Report (Law)

variable {A : Type} [Fintype A] {φ : Group3 →* Equiv.Perm A}
    {T : Reader A} {p : Law A} {s₀ κ δ r C τ γ : ℝ}
    {μ : FieldLaw 2} {U : ℝ → Reader A} {Γ : Reader A → Reader A} {ℓ : Reader A → ℝ}

structure Projection (μ : FieldLaw 2) (T : Reader A) (U : ℝ → Reader A)
    (s₀ r C : ℝ) (Γ : Reader A → Reader A) (ℓ : Reader A → ℝ) : Prop where
  initial : ℓ T = s₀
  center : |ℓ (Γ T) - ℓ T| ≤ C * distance μ (Γ T) T
  pair : ∀ s t, |s-s₀| ≤ r → |t-s₀| ≤ r →
    |ℓ (Γ (U s)) - ℓ (Γ (U t))| ≤ C * distance μ (Γ (U s)) (Γ (U t))

structure Estimate (s₀ r : ℝ) (F : ℝ → ℝ) : Prop where
  center : |F s₀ - s₀| < r/8
  pair : ∀ s t, |s-s₀| ≤ r → |t-s₀| ≤ r → |F s - F t| ≤ (1/16) * |s-t|

theorem Segment.pair (h : Segment φ T p s₀ κ δ r U) (hc : Controls μ φ T δ γ Γ)
    (s t : ℝ) (hs : |s-s₀| ≤ r) (ht : |t-s₀| ≤ r) :
    distance μ (Γ (U s)) (Γ (U t)) ≤ Real.sqrt γ * (2/s₀ * |s-t|) :=
  (hc.pair (h.finite s hs) (h.finite t ht) (h.near s hs μ) (h.near t ht μ)).trans
    (mul_le_mul_of_nonneg_left (h.bound s t hs ht μ) (Real.sqrt_nonneg _))

theorem Segment.project (h : Segment φ T p s₀ κ δ r U) (hC : 0 ≤ C)
    (hc : Controls μ φ T δ γ Γ) (hb : distance μ (Γ T) T ≤ Real.sqrt (2*τ))
    (ht : C * Real.sqrt (2*τ) < r/8 ∧ C * Real.sqrt γ * (2/s₀) ≤ 1/16)
    (hl : Projection μ T U s₀ r C Γ ℓ) :
    Estimate s₀ r (fun s => ℓ (Γ (U s))) := by
  constructor
  · rw [h.center,← hl.initial]
    exact (hl.center.trans (mul_le_mul_of_nonneg_left hb hC)).trans_lt ht.1
  intro s t hs ht'
  refine (hl.pair s t hs ht').trans
    ((mul_le_mul_of_nonneg_left (h.pair hc s t hs ht') hC).trans ?_)
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)

theorem Estimate.inside {F : ℝ → ℝ} (h : Estimate s₀ r F) (hr : 0 < r)
    (s : ℝ) (hs : |s-s₀| ≤ r) : |F s - s₀| < r/4 := by
  have h₁ := h.pair s s₀ hs (by simpa using hr.le)
  exact (abs_sub_le (F s) (F s₀) s₀).trans_lt (by linarith [h.center])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval
end
