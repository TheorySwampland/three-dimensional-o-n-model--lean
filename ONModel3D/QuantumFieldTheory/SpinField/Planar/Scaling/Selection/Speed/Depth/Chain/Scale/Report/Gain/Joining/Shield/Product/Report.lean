module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Factors
import Mathlib.Tactic.Linarith

/-! The powered estimate on the stopped vector passes through all
the later private draws. When the local reference is the tilted law,
its one-sided comparison needs just the reverse insertion bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset MeasureTheory
open scoped Classical

open StatisticalMechanics
open UniqueCFT.Report (Law)
open Raw (Tilt Weight)
open Real (exp)

namespace Letter

variable {Λ : Finset Site} {W I X Ω Y : Type}
    [MeasurableSpace W] [Fintype X] [MeasurableSpace Ω] [MeasurableSpace Y]
    {a b c d C D χ ε : ℝ} {w : Weight Λ W} [IsProbabilityMeasure w.law]
    {t : Tilt (Pattern 2 Λ × W) a b} {s : Tilt (Pattern 2 Λ × W) c d}
    {S : Finset I} {f : I → Pattern 2 Λ × W → ℝ}
    {p q : Law X} {ν : Measure Ω} {u : Pattern 2 Λ × W → Y} {v : Ω → Y}

theorem Removed.compare (h : Removed s t S f C)
    (ht : Process p q (s.weight w).law ν u v) (hu : Measurable u)
    (hp : ∀ g : X → ℝ, (∀ x, g x ∈ Set.Icc 0 1) →
      ratio w s t * p.mean g ≤ D * (q.mean g)^χ)
    (g : Y → ℝ) (hg : Bounded g) :
    (∫ x, g (u x) ∂(t.weight w).law) ≤ exp (C*S.card) * D * (∫ x, g (v x) ∂ν)^χ := by
  obtain ⟨k,hk,h₁,h₂⟩ := ht g hg
  have hb : Bounded (g ∘ u) := ⟨hg.measurable.comp hu,fun _ => hg.lower _,fun _ => hg.upper _⟩
  refine (omitted (w := w) hb h.upper).trans ?_
  rw [h₂,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  change ratio w s t * (∫ x, g (u x) ∂(s.weight w).law) ≤ _
  rw [h₁]
  exact hp k hk

theorem Removed.close (h : Removed s t S f C)
    (ht : Process p q (s.weight w).law ν u v) (hu : Measurable u)
    (hp : ∀ g : X → ℝ, (∀ x, g x ∈ Set.Icc 0 1) →
      q.mean g ≤ ratio w s t * p.mean g + ε)
    (hC : 0 ≤ C) (g : Y → ℝ) (hg : Bounded g) :
    (∫ x, g (v x) ∂ν) ≤ (∫ x, g (u x) ∂(t.weight w).law) + (exp (C*S.card) - 1 + ε) := by
  obtain ⟨k,hk,h₁,h₂⟩ := ht g hg
  have hb : Bounded (g ∘ u) := ⟨hg.measurable.comp hu,fun _ => hg.lower _,fun _ => hg.upper _⟩
  rw [h₂]
  refine (hp k hk).trans ?_
  rw [← h₁,← add_assoc]
  refine add_le_add ((inserted (w := w) hb h.lower).trans ?_) le_rfl
  have : IsProbabilityMeasure (t.weight w).law := t.probability w
  have hx : (∫ x, g (u x) ∂(t.weight w).law) ≤ 1 := by
    simpa using integral_mono (hb.integrable (t.weight w).law) (integrable_const 1) hb.upper
  have hz := mul_le_of_le_one_right
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hC (Nat.cast_nonneg S.card)))) hx
  simp only [Function.comp_apply]
  linarith only [hz]

end Letter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
