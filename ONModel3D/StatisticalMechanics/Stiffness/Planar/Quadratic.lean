module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.PointDecay
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Susceptibility

/-! Quadratic growth of the susceptibility along one sequence of radii holds at
every radius when the ratios satisfy a sliding scale bound. Subquadratic growth
gives the two-point function `o(1/t)` on every coordinate axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness

open Filter MeasureTheory PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open scoped Topology

/-- One radius with a large ratio propagates inward to every smaller radius. -/
theorem quadratic_of_not_tendsto {X : ℕ → ℝ} {K : ℝ} (hK : 0 < K) (hX : ∀ n, 0 ≤ X n)
    (hs : ∀ n m : ℕ, 0 < n → n ≤ m → X m / (m : ℝ) ^ 2 ≤ K * (X n / (n : ℝ) ^ 2))
    (h : ¬ Tendsto (fun n : ℕ => X n / (n : ℝ) ^ 2) atTop (𝓝 0)) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → c * (n : ℝ) ^ 2 ≤ X n := by
  obtain ⟨ε, hε, hf⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, ∃ m, n ≤ m ∧ ε ≤ X m / (m : ℝ) ^ 2 := by
    by_contra! hn
    refine h (Metric.tendsto_atTop.mpr fun ε hε => ?_)
    obtain ⟨n, hn⟩ := hn ε hε
    refine ⟨n, fun m hm => ?_⟩
    rw [Real.dist_0_eq_abs, abs_of_nonneg (div_nonneg (hX m) (sq_nonneg _))]
    exact hn m hm
  refine ⟨ε / K, div_pos hε hK, fun n hn => ?_⟩
  obtain ⟨m, hm, hl⟩ := hf n
  rw [← le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hn) 2), div_le_iff₀' hK]
  exact hl.trans (hs n m hn hm)

/-- Subquadratic box sums give `o(1/t)` on each coordinate axis. -/
theorem axial_decay_of_subquadratic {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
    (hr : IsReflectionPositiveState ν.toMeasure) (hs : IsSpinSymmetric ν)
    (hg : ∀ x, 0 ≤ spinTwoPoint ν x)
    (hX : Tendsto (fun n : ℕ => susceptibility ν n / (n : ℝ) ^ 2) atTop (𝓝 0)) (i : Fin 3) :
    Tendsto (fun t : ℕ => (t : ℝ) * spinTwoPoint ν (Pi.single i (t : ℤ))) atTop (𝓝 0) := by
  have h := hX.const_mul pointDecayConstant
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun t =>
    mul_nonneg (Nat.cast_nonneg t) (hg _)) ?_ h
  filter_upwards [eventually_gt_atTop 0] with t h₀
  have hd := spinTwoPoint_decay hr hs hg h₀ (x := Pi.single i (t : ℤ))
    (by simpa using QFTInfra.LatticeMaximalCorrelation.coord_le_dist_zero (Pi.single i (t : ℤ)) i)
  have hn : (0 : ℝ) < t := Nat.cast_pos.mpr h₀
  refine (mul_le_mul_of_nonneg_left hd hn.le).trans_eq ?_
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness
end
