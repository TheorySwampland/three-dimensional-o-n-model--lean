module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Report.Tail

/-! # The Gaussian report ball at the growing table size -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain


open MeasureTheory Filter
open scoped Topology
namespace Report

open StatisticalMechanics.FixedCenter.Large.Window (noise)

variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω] {ν : ProbabilityMeasure Ω}
    {S : I → Ω → ℝ} {c B L : ℝ}

def threshold (L : ℝ) : ℝ := Real.sqrt (L ^ 3 / 4)

theorem threshold_sq (hl : 64 ≤ L) : threshold L ^ 2 = L ^ 3 / 4 := by
  have hp : 0 ≤ L := by linarith
  exact Real.sq_sqrt (by positivity)

omit [MeasurableSpace Ω] in
theorem outside_ball (hl : 64 ≤ L) (hm : (Fintype.card I : ℝ) ≤ L) (hc : 0 < c)
    {p : Ω × (I → ℝ)} (hy : L ^ 4 < ∑ i, (S i p.1 + p.2 i) ^ 2) :
    1 ≤ barrier c (threshold L) S p := by
  refine barrier_one (r := threshold L) hc (Real.sqrt_nonneg _) p (lt_of_le_of_lt ?_ hy)
  refine (mul_le_mul_of_nonneg_right hm (sq_nonneg _)).trans_eq ?_
  rw [mul_pow, threshold_sq hl]
  ring

private theorem factor_cost {a b : ℝ} (ha : a ≤ -8 * L ^ 2) (hb : b ≤ 1 + L ^ 2)
    (hn : 0 ≤ b) : Real.exp a * b ≤ Real.exp (-7 * L ^ 2) := by
  have he : b ≤ Real.exp (L ^ 2) := hb.trans (by rw [add_comm]; exact Real.add_one_le_exp _)
  refine (mul_le_mul (Real.exp_le_exp.mpr ha) he hn (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

theorem threshold_integral (hl : 64 ≤ L) (hm : (Fintype.card I : ℝ) ≤ L)
    (hc : 32 ≤ c * L) (hB : 0 ≤ B) (hb : B ≤ L) (hs : ∀ i, Posterior.Controlled ν c B (S i)) :
    (∫ p, barrier c (threshold L) S p ∂ν.toMeasure.prod (noise I)) ≤
      Real.exp (-6 * L ^ 2) := by
  refine (barrier_integral hs _).trans ?_
  rw [threshold_sq hl, mul_comm (2 * (Fintype.card I : ℝ))]
  have hp : 1 ≤ L := by linarith
  have he : 2 ≤ Real.exp (L ^ 2) :=
    le_trans (by linarith only [sq_nonneg (L - 1), hp]) (Real.add_one_le_exp _)

  have e : Real.exp (-7 * L ^ 2) + Real.exp (-7 * L ^ 2) ≤ Real.exp (-6 * L ^ 2) := by
    rw [← two_mul]
    refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  refine le_trans (add_le_add (factor_cost ?_ ?_ (by positivity))
    (factor_cost ?_ ?_ (by positivity))) e
  · linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg L)]
  · exact add_le_add le_rfl ((mul_le_mul hm hb hB (by positivity)).trans_eq (sq L).symm)
  · linarith only [power_step hl (show 2 < 3 by decide)]
  · linarith only [sq_nonneg (L - 1), hm]

end Report

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
