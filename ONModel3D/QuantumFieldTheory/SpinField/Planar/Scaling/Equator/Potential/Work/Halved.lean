module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Work.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Work
import Mathlib.Tactic.Linarith

/-! Deduce the adjacent-band work comparison from the unequal-angle
radius identity and force order at a single pair of turns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Work

/-- The second turn is half the first. W' is the work in this
unequal pair. Its first-radius identity keeps the signed contributions
of both isolated turns before any estimates are applied. -/
structure Halved (Q : ℝ → ℝ → ℝ → ℝ → ℝ) (U : ℝ → ℝ → ℝ → ℝ)
    (b : ℕ → ℝ) (G : ℕ → ℝ → ℝ) (W W' : ℕ → ℝ → ℝ → ℝ) : Prop where
  integrable : ∀ a t j, IntervalIntegrable (edge W' a t j) volume (-(a : ℝ)) a
  loss : ∀ j x y, Real.pi * (W (j + 1) x y - W' j x y) ≤
    U (b (j + 1)) x y - Q x y (b (j + 1)) (b (j + 2))
  change : ∀ a t j, edge (cross Q b) a t j a - edge (cross Q b) a t j (-(a : ℝ)) =
    2 * radial G a t (j + 1) - radial G a t (j + 2) +
      2 * Real.pi * (∫ s in (-(a : ℝ))..(a : ℝ), edge W' a t j s)

variable {M U : ℝ → ℝ → ℝ → ℝ} {Q : ℝ → ℝ → ℝ → ℝ → ℝ}
  {B : ℝ} {b : ℕ → ℝ}
  {W W' : ℕ → ℝ → ℝ → ℝ} {G : ℕ → ℝ → ℝ}

namespace Halved

variable (h : Halved Q U b G W W') (hm : Angles Q M U B) (hb : Aperture b B)
  (hd : ∀ j : ℕ, 2 * b (j + 1) = b j) (hv : Variation (M ∘ b) G W) (hw : Directed W)

include h hm hb hd hv hw

private theorem integral (a : ℕ) (t : ℝ) (j : ℕ) :
    Real.pi * (mass a (edge W a t (j + 1)) -
      ∫ s in (-(a : ℝ))..(a : ℝ), edge W' a t j s) ≤
      2 * ((∫ s in (-(a : ℝ))..(a : ℝ), edge (M ∘ b) a t j s) -
        ∫ s in (-(a : ℝ))..(a : ℝ), edge (M ∘ b) a t (j + 2) s) := by
  have h₁ : IntervalIntegrable (edge W a t (j + 1)) volume (-(a : ℝ)) a :=
    hw.integrable _ _ _ _ _
  have h₂ := h.integrable a t j
  have hi (r : ℕ) := (hw.continuous_edge hv a t r).intervalIntegrable (μ := volume) (-(a : ℝ)) a
  rw [mass_eq hw, ← intervalIntegral.integral_sub h₁ h₂,
    ← intervalIntegral.integral_sub (hi j) (hi (j + 2)),
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  have ha : -(a : ℝ) ≤ a := (neg_nonpos.mpr (Nat.cast_nonneg a)).trans (Nat.cast_nonneg a)
  refine intervalIntegral.integral_mono_on ha
    ((h₁.sub h₂).const_mul Real.pi) (((hi j).sub (hi (j + 2))).const_mul 2) ?_
  intro s _
  exact (h.loss j (t + s) (t + -(a : ℝ))).trans (hm.errors hb hd j _ _).2

/-- Subtract the two measured variations. Only the radial increment,
the angular difference and its two endpoint values remain. -/
theorem adjacent : Adjacent (M ∘ b) G W := by
  intro a t j
  have hpoint (s : ℝ) :
      |edge (cross Q b) a t j s - edge (M ∘ b) a t (j + 1) s| ≤
        2 * (edge (M ∘ b) a t j s - edge (M ∘ b) a t (j + 2) s) :=
    (hm.errors hb hd j (t + s) (t + -(a : ℝ))).1
  have hend := (abs_le.mp (hpoint a)).2
  have hbeg := (abs_le.mp (hpoint (-(a : ℝ)))).1
  have hc := h.change a t j
  have he := hw.balance hv a t (j + 1)
  have hi := h.integral hm hb hd hv hw a t j
  unfold frame
  linarith only [hend, hbeg, hc, he, hi]

end Halved

end Work

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
