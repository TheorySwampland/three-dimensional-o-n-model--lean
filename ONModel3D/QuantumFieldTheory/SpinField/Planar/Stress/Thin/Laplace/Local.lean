module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Laplace.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Laplace.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalMoment

/-! # Local moments of every scalar field limit -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace

open MeasureTheory

open Critical Filter QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 1}
  {C ε M : ℝ} {x : Point 2} {f g : RealTest}

variable {s q : ℕ → ℕ}

/-- The constant is independent of the center, the support radius and
the amplitude. The proof uses only the weak scalar projection of the law. -/
theorem localMoment (h : Law.Control ν C) (hs : ∀ n, 1 ≤ s n)
    (hq : Tendsto q atTop atTop) (hl : Law.Limit ν s q μ) :
    OrderedPhase.Wick.HasLocalMoment μ := by
  intro m
  refine ⟨((2*m).factorial : ℝ) * (2 * Real.exp (4 * rate C)), by positivity, ?_⟩
  intro x ε M hε hM f hf hsupp
  have hb : TestBound (projectTest 0 f) x ε M := by
    refine ⟨hε, hM, fun y => ?_, fun y hy => ?_⟩
    · rw [projectTest_apply, ← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (f y) 0).trans (hf y)
    · rw [projectTest_apply, hsupp y hy]
      rfl
  have he : componentTest 0 (projectTest 0 f) = f := by
    have hh := sum_component_project f
    change (∑ i : Fin 1, componentTest (N := 1) i (projectTest (N := 1) i f)) = f at hh
    rw [Fin.sum_univ_one] at hh
    exact hh
  have hu := reading_exp_limit h hs hq hb (hl.weak _)
  rw [he] at hu
  exact even_of_exp (mul_nonneg (by norm_num) (rate_nonneg _)) (by positivity) hu m


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace
end
