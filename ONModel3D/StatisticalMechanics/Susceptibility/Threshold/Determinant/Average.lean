module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Frame

/-! The discriminant controls the weighted average. Its constant term
is the response of the translated insertion, and the second coefficient
need only be bounded for each fixed averaging window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant

open PhaseDiagram Synchronous Direction Filter
open scoped Topology

variable {β : ℝ} {y : Point}

namespace Frame

variable (F : Frame)

theorem cross_eq (β : ℝ) (y : Point) (p : Point × Point) :
    F.cross β y p =
      determinant (XY.freeState β) (F.X y) F.Y (cosine (F.charge p.1 p.2)) / F.a ^ 4 / F.H := by
  simp only [cross, m, h, l, f, ell, W, dipole, charge, determinant, cov, mul_smul_comm,
    smul_mul_assoc, map_smul, smul_eq_mul, div_eq_mul_inv, ← inv_pow]
  ring

theorem average_eq (β : ℝ) (y : Point) (S : Sample) :
    F.average β y S =
      (∑ j, (S.w j / F.a ^ 4) *
        determinant (XY.freeState β) (F.X y) F.Y (cosine (F.charge (S.p j).1 (S.p j).2))) /
      F.H := by
  rw [average, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cross_eq]
  ring

theorem average_sq (hβ : 0 ≤ β) (hX : Positive (F.X y)) (hY : Positive F.Y)
    (S : Sample) :
    2 * (F.average β y S) ^ 2 ≤ F.ell β (F.X y) * F.quadratic β y S := by
  rw [average_eq, ell, quadratic, div_pow, ← mul_div_assoc, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right
    (determinant_sq _ _ hβ hX hY) (sq_nonneg _)

end Frame

/-- Positivity at the two ends and the decay of the constant term. -/
structure Vanishing (β : ℝ) (F : ℕ → Frame) (y : Point) : Prop where
  positive : ∀ᶠ i in atTop, 0 < (F i).H ∧ Positive ((F i).X y) ∧ Positive (F i).Y
  zero : Tendsto (fun i => (F i).ell β ((F i).X y)) atTop (𝓝 0)

variable {F : ℕ → Frame}

theorem Vanishing.average (h : Vanishing β F y) (hβ : 0 ≤ β)
    {S : ℕ → Sample} {C : ℝ} (hb : ∀ᶠ i in atTop, (F i).quadratic β y (S i) ≤ C) :
    Tendsto (fun i => (F i).average β y (S i)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hl := h.zero.mul_const C
  rw [zero_mul] at hl
  filter_upwards [h.positive, hb, hl.eventually_lt_const (sq_pos_of_pos hε)]
    with i hi hc hlt
  have he : 0 ≤ (F i).ell β ((F i).X y) :=
    div_nonneg (cov_nonneg hβ hi.2.1 hi.2.2) hi.1.le
  have hs := ((F i).average_sq hβ hi.2.1 hi.2.2 (S i)).trans_lt
    ((mul_le_mul_of_nonneg_left hc he).trans_lt hlt)
  rw [Real.dist_eq, sub_zero]
  refine (sq_lt_sq₀ (abs_nonneg _) hε.le).mp ?_
  rw [sq_abs]
  linarith only [hs, sq_nonneg ((F i).average β y (S i))]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant
end
