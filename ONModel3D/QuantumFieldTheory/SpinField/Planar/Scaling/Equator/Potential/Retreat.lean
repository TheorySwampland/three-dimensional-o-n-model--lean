module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Variation
import Mathlib.Tactic.Linarith

/-! One fixed-angle radial budget controls backward motion of both labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

variable {V W : ℕ → ℝ → ℝ → ℝ} {G : ℕ → ℝ → ℝ} {L t x y : ℝ}

/-- Negative radial cost on one interval ending at the reference
radius. Only the first, fixed aperture is used here. -/
def retreat (G : ℕ → ℝ → ℝ) (L t : ℝ) :=
  ∫ u in (-L)..(0 : ℝ), max (-G 0 (t + u)) 0

/-- Moving toward an earlier time can increase a reading only through
the negative part of the radial comparison. -/
theorem Variation.radial_retreat (h : Variation V G W)
    (ho : ∀ k u, G 0 u ≤ G k u) (k : ℕ) (hx : x ∈ Icc (-L) 0) :
    (∫ u in (0 : ℝ)..x, G k (t + u)) ≤ retreat G L t := by
  have hi (a : ℝ) : IntervalIntegrable (fun u => max (-G 0 (t + u)) 0) volume a 0 :=
    intervalIntegrable_iff.mpr ((h.integrable 0 t a 0).def'.neg.sup (integrable_zero _ _ _))
  rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
  have hn : IntervalIntegrable (fun u => -G k (t + u)) volume x 0 :=
    (h.integrable k t x 0).neg
  exact (intervalIntegral.integral_mono_on hx.2 hn (hi x)
    (fun u _ => (neg_le_neg (ho k _)).trans (le_max_left _ _))).trans
    (intervalIntegral.integral_mono_interval hx.1 hx.2 le_rfl
      (.of_forall fun _ => le_max_right _ _) (hi (-L)))

theorem Variation.first_leg (h : Variation V G W)
    (ho : ∀ k u, G 0 u ≤ G k u) (hw : ∀ k u v, 0 ≤ W k u v)
    (k : ℕ) (hx : x ∈ Icc (-L) 0) (t y : ℝ) :
    V k (t + x) (t + y) ≤ V k t (t + y) + Real.pi / 2 * retreat G L t := by
  have hneg : (∫ u in (0 : ℝ)..x, W k (t + u) (t + y)) ≤ 0 := by
    rw [intervalIntegral.integral_symm]
    exact neg_nonpos.mpr (intervalIntegral.integral_nonneg hx.2 fun _ _ => hw _ _ _)
  rw [h.change]
  exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hneg)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.radial_retreat ho k hx)
      (half_pos Real.pi_pos).le))

/-- Compare two earlier labels with the actual terminal diagonal.
The same single fixed-angle cost pays for both labels. -/
theorem Variation.retreat_bound (h : Variation V G W)
    (ho : ∀ k u, G 0 u ≤ G k u) (hw : ∀ k u v, 0 ≤ W k u v)
    (k : ℕ) (hx : x ∈ Icc (-L) 0) (hy : y ∈ Icc (-L) 0) (t : ℝ) :
    V k (t + x) (t + y) ≤ V k t t + Real.pi * retreat G L t := by
  have hx' := h.first_leg ho hw k hx t y
  have hy' := h.first_leg ho hw k hy t 0
  rw [add_zero, h.symm k (t + y)] at hy'
  linarith only [hx', hy']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
