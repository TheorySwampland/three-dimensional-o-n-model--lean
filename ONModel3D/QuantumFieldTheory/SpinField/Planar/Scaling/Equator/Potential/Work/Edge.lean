module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Retreat
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A fixed second radius reads the full integrated work on a window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Work

/-- Work at the smallest second radius dominates every other label
in the same compact window. -/
def edge (W : ℕ → ℝ → ℝ → ℝ) (a : ℕ) (t : ℝ) (k : ℕ) (s : ℝ) :=
  W k (t + s) (t + -(a : ℝ))

/-- Signed radial part of the first-radius increment. -/
def radial (G : ℕ → ℝ → ℝ) (a : ℕ) (t : ℝ) (k : ℕ) :=
  Real.pi / 2 * ∫ s in (-(a : ℝ))..(a : ℝ), G k (t + s)

/-- Linear combination of the angular integral and the two endpoint
readings in the comparison between adjacent dyadic angles. -/
def frame (V : ℕ → ℝ → ℝ → ℝ) (a : ℕ) (t : ℝ) (k : ℕ) :=
  4 * (∫ s in (-(a : ℝ))..(a : ℝ), edge V a t k s) +
    2 * (edge V a t k (-(a : ℝ)) + edge V a t k a)

/-- The force orientation and the finite-interval integrability
needed for reading the one-radius identity on the left edge. -/
structure Directed (W : ℕ → ℝ → ℝ → ℝ) : Prop where
  nonneg : ∀ k u v, 0 ≤ W k u v
  order : ∀ k u, Antitone (W k u)
  integrable : ∀ k t y u v, IntervalIntegrable (fun s => W k (t + s) y) volume u v

variable {V W : ℕ → ℝ → ℝ → ℝ} {G : ℕ → ℝ → ℝ}

theorem Directed.balance (hw : Directed W) (h : Variation V G W) (a : ℕ) (t : ℝ) (k : ℕ) :
    edge V a t k a - edge V a t k (-(a : ℝ)) =
      radial G a t k + Real.pi * mass a (edge W a t k) := by
  have ha : -(a : ℝ) ≤ a := (neg_nonpos.mpr (Nat.cast_nonneg a)).trans (Nat.cast_nonneg a)
  have he : mass a (edge W a t k) = ∫ s in (-(a : ℝ))..(a : ℝ), edge W a t k s := by
    rw [intervalIntegral.integral_of_le ha, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Icc fun s _ => abs_of_nonneg (hw.nonneg _ _ _)
  rw [he, radial, ← intervalIntegral.integral_add_adjacent_intervals
    (h.integrable k t _ (0 : ℝ)) (h.integrable k t _ _)]
  have hwi (u v : ℝ) := hw.integrable k t (t + -(a : ℝ)) u v
  unfold edge
  rw [← intervalIntegral.integral_add_adjacent_intervals (hwi _ 0) (hwi _ _),
    h.change k t (a : ℝ) (-(a : ℝ)), h.change k t (-(a : ℝ)) (-(a : ℝ)),
    intervalIntegral.integral_symm (-(a : ℝ)) (0 : ℝ),
    intervalIntegral.integral_symm (-(a : ℝ)) (0 : ℝ)]
  ring

theorem radial_lower (h : Variation V G W)
    (ho : ∀ k u, G 0 u ≤ G k u) (a : ℕ) (t : ℝ) (k : ℕ) :
    -radial G a t k ≤ Real.pi / 2 * retreat G (2 * a) (t + a) := by
  have hx : -(2 * (a : ℝ)) ∈ Icc (-(2 * (a : ℝ))) 0 :=
    ⟨le_rfl, neg_nonpos.mpr (by positivity)⟩
  have ht := h.radial_retreat (t := t + a) ho k hx
  rw [intervalIntegral.integral_symm, intervalIntegral.integral_comp_add_left,
    add_zero, show t + (a : ℝ) + -(2 * a) = t + -(a : ℝ) by ring] at ht
  rw [radial, intervalIntegral.integral_comp_add_left, ← mul_neg]
  exact mul_le_mul_of_nonneg_left ht (half_pos Real.pi_pos).le

end Work

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
