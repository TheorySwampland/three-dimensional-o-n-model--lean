module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Report.Ball
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Cluster.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.MeanAbs

/-!
# Transfer of the local estimate to the true mean absolute error

The sampling law may differ from the law defining the derivatives.
The only additional input about a row is its raw second moment.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain


open MeasureTheory Filter
open scoped Topology
namespace Report

open StatisticalMechanics.FixedCenter.Large.Window (noise)
open Posterior.Cluster

variable {L c B : ℝ}

private theorem split {a f G : ℝ} (ha : 0 < a) (hG : 1 ≤ G) :
    |f| ≤ a * f ^ 2 + a⁻¹ * G := by
  have h : |f| ≤ a * f ^ 2 + a⁻¹ := by
    apply (mul_le_mul_iff_right₀ ha).mp
    rw [mul_add, mul_inv_cancel₀ ha.ne']
    have hs := sq_nonneg (a * |f| - 1)
    rw [sub_sq, mul_pow, sq_abs] at hs
    linarith only [hs, mul_nonneg ha.le (abs_nonneg f)]
  exact h.trans (add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hG))

private theorem tail_gain (hl : 64 ≤ L) :
    Real.exp (-(L ^ 6)) + (Real.exp (-3 * L ^ 2) * Real.exp (L ^ 2) +
      (Real.exp (-3 * L ^ 2))⁻¹ * Real.exp (-6 * L ^ 2)) ≤ Real.exp (-(L ^ 2)) := by
  have hp : 3 ≤ Real.exp (L ^ 2) :=
    le_trans (by linarith only [sq_nonneg (L - 1), hl]) (Real.add_one_le_exp _)
  rw [← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
  calc
    _ ≤ Real.exp (-2 * L ^ 2) + (Real.exp (-2 * L ^ 2) + Real.exp (-2 * L ^ 2)) := by
      gcongr
      all_goals linarith only [power_step hl (show 2 < 6 by decide), sq_nonneg L]
    _ = 3 * Real.exp (-2 * L ^ 2) := by ring
    _ ≤ Real.exp (L ^ 2) * Real.exp (-2 * L ^ 2) :=
      mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω] {ν : ProbabilityMeasure Ω}
    {S : I → Ω → ℝ} {f : Ω × (I → ℝ) → ℝ}

theorem mean_abs (hl : 64 ≤ L) (hm : (Fintype.card I : ℝ) ≤ L)
    (hc : 0 < c) (hr : 32 ≤ c * L) (hB : 0 ≤ B) (hb : B ≤ L)
    (hs : ∀ i, Posterior.Controlled ν c B (S i))
    (hf : Square (ν.toMeasure.prod (noise I)) f (Real.exp (L ^ 2)))
    (he : ∀ p : Ω × (I → ℝ), (∑ i, (S i p.1 + p.2 i) ^ 2) ≤ L ^ 4 →
      |f p| ≤ Real.exp (-(L ^ 6))) :
    MeanAbs (ν.toMeasure.prod (noise I)) f (Real.exp (-(L ^ 2))) := by
  let a := Real.exp (-3 * L ^ 2)
  have ha : 0 < a := Real.exp_pos _
  have hi := hf.integrable.const_mul a
  have hj := (barrier_integrable hs (threshold L)).const_mul a⁻¹
  have hk := (integrable_const (Real.exp (-(L ^ 6)))).add (hi.add hj)
  refine ⟨hf.mean_integrable, (integral_mono hf.mean_integrable.abs hk ?_).trans ?_⟩
  · intro p
    have hp := barrier_nonneg c (threshold L) S p
    by_cases hx : (∑ i, (S i p.1 + p.2 i) ^ 2) ≤ L ^ 4
    · exact le_add_of_le_of_nonneg (he p hx) (add_nonneg (mul_nonneg ha.le (sq_nonneg _))
        (mul_nonneg (inv_nonneg.mpr ha.le) hp))

    exact le_add_of_nonneg_of_le (Real.exp_pos _).le
      (split ha (outside_ball hl hm hc (p := p) (not_le.mp hx)))
  rw [integral_add' (integrable_const _) (hi.add hj), integral_add' hi hj,
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
  exact (add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left hf.le ha.le)
    (mul_le_mul_of_nonneg_left (threshold_integral hl hm hr hB hb hs)
      (inv_nonneg.mpr ha.le)))).trans (tail_gain hl)

end Report

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
