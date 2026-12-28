module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Work.Angles
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Work.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Aperture
import Mathlib.Tactic.Linarith

/-! Endpoint and force errors for one neighboring pair of unequal turns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Work

variable {M U : ℝ → ℝ → ℝ → ℝ} {Q : ℝ → ℝ → ℝ → ℝ → ℝ}
  {B : ℝ} {b : ℕ → ℝ}
  {V W : ℕ → ℝ → ℝ → ℝ} {G : ℕ → ℝ → ℝ}

/-- Hold the second radius fixed at the left endpoint. Local
integrability of the derivatives gives continuity of the table there. -/
theorem Directed.continuous_edge (hw : Directed W) (hv : Variation V G W)
    (a : ℕ) (t : ℝ) (j : ℕ) : Continuous (edge V a t j) := by
  have he : edge V a t j = fun x => V j t (t + -(a : ℝ)) +
      Real.pi / 2 * (∫ u in (0 : ℝ)..x, G j (t + u)) +
      Real.pi * (∫ u in (0 : ℝ)..x, W j (t + u) (t + -(a : ℝ))) :=
    funext fun x => hv.change _ _ _ _
  rw [he]
  exact (continuous_const.add (continuous_const.mul
    (intervalIntegral.continuous_primitive (hv.integrable j t) 0))).add
      (continuous_const.mul
        (intervalIntegral.continuous_primitive (hw.integrable j t (t + -(a : ℝ))) 0))

theorem mass_eq (hw : Directed W) (a : ℕ) (t : ℝ) (j : ℕ) :
    mass a (edge W a t j) = ∫ s in (-(a : ℝ))..(a : ℝ), edge W a t j s := by
  have ha : -(a : ℝ) ≤ a := (neg_nonpos.mpr (Nat.cast_nonneg a)).trans (Nat.cast_nonneg a)
  rw [intervalIntegral.integral_of_le ha, ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Icc fun s _ => abs_of_nonneg (hw.nonneg _ _ _)

/-- Evaluate the unequal-turn mean when the smaller turn has index j+2. -/
def cross (Q : ℝ → ℝ → ℝ → ℝ → ℝ) (b : ℕ → ℝ) (j : ℕ) :=
  uneven Q (b (j + 2))

/-- Both errors are charged to the same two-step angular difference.
The independent turn variables are used before taking the mean. -/
theorem Angles.errors (h : Angles Q M U B) (hb : Aperture b B)
    (hd : ∀ j : ℕ, 2 * b (j + 1) = b j) (j : ℕ) (x y : ℝ) :
    |cross Q b j x y - M (b (j + 1)) x y| ≤
      2 * (M (b j) x y - M (b (j + 2)) x y) ∧
    U (b (j + 1)) x y - Q x y (b (j + 1)) (b (j + 2)) ≤
      2 * (M (b j) x y - M (b (j + 2)) x y) := by
  have h₀ := hb.valid j
  have h₁ := hb.valid (j + 1)
  have h₂ := hb.valid (j + 2)
  have ht := h.bracket h₂.1 (by rw [hd (j + 1)]; exact h₁.2) x y
  rw [hd (j + 1)] at ht
  have hu := h.sector.upper h₁.1 (by rw [hd]; exact h₀.2) x y
  rw [hd] at hu
  have hm := h.sector.order x y h₁ h₀ (hb.order (Nat.le_succ j))
  have hn := h.sector.order x y h₂ h₁ (hb.order (Nat.le_succ (j + 1)))
  have hl := h.sector.lower h₂ x y
  rw [h.endpoint x y _ ⟨h₂.1.le, h₂.2⟩] at hl
  have hq := hl.trans (h.mono x y _ _ _ _ h₂.1.le
    (hb.order (Nat.le_succ (j + 1))) h₁.2 h₂.1.le le_rfl h₂.2)
  unfold cross
  exact ⟨abs_le.mpr ⟨by linarith only [hm, hn, ht.1], by linarith only [hn, ht.2, hu]⟩,
    by linarith only [hu, hq, hn]⟩

end Work

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
