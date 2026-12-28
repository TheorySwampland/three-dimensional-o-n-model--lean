module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Sector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The unequal-turn mean at a half angle is between the smaller
sector mean and the larger angular endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Work

/-- The force measurement Q includes the common disk terms and the
factor π times the sum of the two radii. Its last two arguments are
the two turns, which can be varied independently. -/
structure Angles (Q : ℝ → ℝ → ℝ → ℝ → ℝ)
    (M U : ℝ → ℝ → ℝ → ℝ) (B : ℝ) : Prop where
  positive : 0 < B
  mono : ∀ x y u v r s, 0 ≤ u → u ≤ r → r ≤ B → 0 ≤ v → v ≤ s → s ≤ B →
    Q x y u v ≤ Q x y r s
  endpoint : ∀ x y u, u ∈ Icc 0 B → U u x y = Q x y u u
  mean : ∀ u ∈ Ioc 0 B, ∀ x y, u * M u x y = ∫ r in (0 : ℝ)..u, U r x y

/-- Keep the turn difference equal to v while increasing the second
turn from zero to v. -/
def uneven (Q : ℝ → ℝ → ℝ → ℝ → ℝ) (v x y : ℝ) :=
  (∫ r in (0 : ℝ)..v, Q x y (v + r) r) / v

variable {M U : ℝ → ℝ → ℝ → ℝ} {Q : ℝ → ℝ → ℝ → ℝ → ℝ}
  {B : ℝ} {b : ℕ → ℝ}

namespace Angles

variable (h : Angles Q M U B)

include h

theorem sector : Sector M U B := by
  have hm (x y : ℝ) : MonotoneOn (fun u => U u x y) (Icc 0 B) := by
    intro r hr s hs hle
    change U r x y ≤ U s x y
    rw [h.endpoint x y r hr, h.endpoint x y s hs]
    exact h.mono x y _ _ _ _ hr.1 hle hs.2 hr.1 hle hs.2
  refine ⟨h.positive, fun x y => (hm x y).mono Ioc_subset_Icc_self, ?_, h.mean⟩
  intro x y
  apply MonotoneOn.intervalIntegrable
  rw [uIcc_of_le h.positive.le]
  exact hm x y

theorem bracket {v : ℝ} (hv : 0 < v) (hB : 2 * v ≤ B) (x y : ℝ) :
    M v x y ≤ uneven Q v x y ∧ uneven Q v x y ≤ U (2 * v) x y := by
  have hvB : v ≤ B := by linarith only [hv, hB]
  have hi : IntervalIntegrable (fun r => U r x y) volume 0 v := by
    apply (h.sector.integrable _ _).mono_set
    rw [uIcc_of_le hv.le, uIcc_of_le h.positive.le]
    exact Icc_subset_Icc le_rfl hvB
  have hj : IntervalIntegrable (fun r => Q x y (v + r) r) volume 0 v := by
    apply MonotoneOn.intervalIntegrable
    rw [uIcc_of_le hv.le]
    intro r hr s hs hrs
    exact h.mono x y _ _ _ _ (add_nonneg hv.le hr.1) (add_le_add le_rfl hrs)
      (by linarith only [hs.2, hB]) hr.1 hrs (hs.2.trans hvB)
  constructor
  · apply (le_div_iff₀' hv).mpr
    rw [h.mean v ⟨hv, hvB⟩]
    apply intervalIntegral.integral_mono_on hv.le hi hj
    intro r hr
    rw [h.endpoint x y r ⟨hr.1, hr.2.trans hvB⟩]
    exact h.mono x y _ _ _ _ hr.1 (le_add_of_nonneg_left hv.le)
      (by linarith only [hr.2, hB]) hr.1 le_rfl (hr.2.trans hvB)
  · apply (div_le_iff₀' hv).mpr
    have hu := intervalIntegral.integral_mono_on hv.le hj
      (intervalIntegrable_const (c := U (2 * v) x y)) (by
        intro r hr
        rw [h.endpoint x y _ ⟨by positivity, hB⟩]
        exact h.mono x y _ _ _ _ (add_nonneg hv.le hr.1)
          (by linarith only [hr.2]) hB hr.1 (by linarith only [hv, hr.2]) hB)
    rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hu

end Angles

end Work

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
