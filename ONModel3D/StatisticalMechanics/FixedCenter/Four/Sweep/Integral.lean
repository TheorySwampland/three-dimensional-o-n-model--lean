module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep.Mixture

/-! Averaging an upper bound over an auxiliary signal distribution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep

open Filter MeasureTheory LeeYang PhaseDiagram Moderate Scan Precise
open scoped Topology
open Record (law mean_eq_integral)

variable {N : ℕ+} {a b c : Fin N} {T : Type} [Fintype T] [DecidableEq T] {R : ℕ}
  {hab : a ≠ b} {H : (Vertex T → Spin N) → ℝ} {P : Plan T R} {j : Fin R}
  {w F G : Table T R N}

theorem avg_integral_le {Z : Type} [MeasurableSpace Z] (ν : Measure Z)
    [IsProbabilityMeasure ν] (hH : Continuous H) (hP : P.Valid)
    {A : Z → Table T R N} {D : ℝ}
    (hi : ∀ i ω, Integrable (fun q => A q.1 i ω q.2) (ν.prod (law H)))
    (ha : ∀ z, avg H P (A z) ≤ D)
    (hF : ∀ i ω σ, 0 ≤ F i ω σ)
    (hle : ∀ i ω σ, F i ω σ ≤ ∫ z, A z i ω σ ∂ν) :
    avg H P F ≤ D := by
  have := Record.law_probability hH
  let B i ω z := ∫ σ, A z i ω σ ∂law H
  have hb (i : T) (ω : Tape T R) : Integrable (fun z => pathMass P.p ω * B i ω z) ν :=
    (hi i ω).integral_prod_left.const_mul _
  have hb' (i : T) : Integrable (fun z => ∑ ω, pathMass P.p ω * B i ω z) ν :=
    integrable_finsetSum _ fun ω _ => hb i ω
  have hb'' : Integrable (fun z => avg H P (A z)) ν := by
    simp only [avg, mean_eq_integral]
    exact (integrable_finsetSum _ fun i _ => hb' i).const_mul _
  refine le_trans (b := ∫ z, avg H P (A z) ∂ν) ?_
    ((integral_mono hb'' (integrable_const D) ha).trans_eq (by simp))
  simp only [avg, mean_eq_integral]
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [integral_finsetSum _ fun i _ => hb' i]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_finsetSum _ fun ω _ => hb i ω]
  refine Finset.sum_le_sum fun ω _ => ?_
  unfold B
  rw [integral_const_mul, integral_integral_swap (f := fun z σ => A z i ω σ) (hi i ω)]
  exact mul_le_mul_of_nonneg_left
    (integral_mono_of_nonneg (ae_of_all _ (hF i ω)) (hi i ω).integral_prod_right
      (ae_of_all _ (hle i ω))) (pathMass_nonneg (fun r => (hP.1 r).le) hP.2.1 ω)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep
end
