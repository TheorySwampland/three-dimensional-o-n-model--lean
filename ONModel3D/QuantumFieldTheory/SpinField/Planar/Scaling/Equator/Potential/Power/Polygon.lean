module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Corner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Geometric
import Mathlib.Tactic.Linarith

/-! The measured polygon comparison gives a diagonal bound linear
in the number of doublings. This is enough for the untruncated
power average, even without a sharper bound on the accumulated cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Power

/-- The entropy of the polygon after subtracting its perimeter term
is f. The splitting estimate uses the same radial endpoint on both
sides. The measured shoulder uses its true tangent endpoint. -/
structure Polygon (V : ℕ → ℝ → ℝ → ℝ) (b : ℕ → ℝ) (B : ℝ) where
  f : ℕ → ℝ → ℝ
  K : ℝ → ℝ → ℝ
  C : ℝ
  D : ℝ
  small : B ≤ 1
  start : b 0 = B
  halve : ∀ k, b (k+1) = b k / 2
  corner : Corner K B D
  first : ∀ t, |V 0 t t| ≤ C
  split : ∀ k t, |f (k+1) t - f k t - correction K (b k) (edge (b k) t) +
    correction K (b (k+1)) (edge (b k) t)| ≤ C
  measure : ∀ k t, |V k t t - f k t - correction K (b k) (cutoff (b k) t)| ≤ C

variable {V : ℕ → ℝ → ℝ → ℝ} {b : ℕ → ℝ} {B : ℝ}

theorem Polygon.geometric (h : Polygon V b B) (hb : Aperture b B) : Geometric b B := by
  refine geometric_of_ratio hb h.small h.start (half_pos zero_lt_one)
    (half_lt_self zero_lt_one) (fun k => ?_)
  rw [h.halve]
  linarith

theorem Polygon.step (h : Polygon V b B) (hb : Aperture b B) (k : ℕ) (t : ℝ) :
    |V (k+1) t t - V k t t| ≤ 3 * h.C + 2 * (2 * Real.pi * h.D * distance) := by
  have hs := hb.valid k
  have hn := hb.valid (k+1)
  have ha := cutoff_le (b := b k) ⟨hs.1, hs.2.trans h.small⟩
    (u := b k) ⟨half_le_self hs.1.le, le_rfl⟩ t
  have hd := cutoff_le (b := b k) ⟨hs.1, hs.2.trans h.small⟩ (u := b (k+1))
    ⟨(h.halve _).ge, hb.order (Nat.le_succ k)⟩ t
  have hp := mul_nonneg Real.two_pi_pos.le h.corner.nonneg
  have hu := (h.corner.shift hs _ _).trans (mul_le_mul_of_nonneg_left ha hp)
  have hv := (h.corner.shift hn _ _).trans (mul_le_mul_of_nonneg_left hd hp)
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp hu, abs_le.mp hv, abs_le.mp (h.split k t),
    abs_le.mp (h.measure k t), abs_le.mp (h.measure (k+1) t)]

/-- A single fixed-angle bound and one uniform estimate for splitting
each edge imply linear growth at every physical radius. -/
theorem Polygon.linear (h : Polygon V b B) (hb : Aperture b B) : Linear V := by
  have hc := (abs_nonneg _).trans (h.first 0)
  have hd := mul_nonneg (mul_nonneg Real.two_pi_pos.le h.corner.nonneg) distance_nonneg
  let A := 3 * h.C + 2 * (2 * Real.pi * h.D * distance)
  have hca : h.C ≤ A := by
    unfold A
    linarith only [hc, hd]
  refine ⟨A, hc.trans hca, ?_⟩
  intro k
  induction k with
  | zero =>
      intro t
      rw [Nat.cast_zero, zero_add, mul_one]
      exact (h.first t).trans hca
  | succ k ih =>
      intro t
      rw [Nat.cast_succ, mul_add A ((k : ℝ) + 1), mul_one]
      have hh := abs_sub_abs_le_abs_sub (V (k+1) t t) (V k t t)
      have hh' : |V (k+1) t t| - |V k t t| ≤ A := hh.trans (h.step hb k t)
      linarith only [ih t, hh']

end Power

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
