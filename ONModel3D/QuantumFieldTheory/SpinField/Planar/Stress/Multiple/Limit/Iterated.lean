module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Limit.Definition

/-!
# Contracting the spectator widths first

A joint limit on the open orthant is unchanged by first passing to
the limit on all coordinates except the first. No bound uniform in
the size of the first coordinate is required of the inner limits.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian MeasureTheory Filter QFTInfra.Field.CorrelationFunction
open Expansion.Compact (packed Shrinks Pointwise)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B r : ℝ} {k m n : ℕ}

theorem cons_positive (k : ℕ) :
    Tendsto (fun p : ℝ × (Fin k → ℝ) => (Fin.cons p.1 p.2 : Fin (k+1) → ℝ))
      ((𝓝[>] 0) ×ˢ positive k) (positive (k+1)) := by
  apply tendsto_positive
  intro i
  cases i using Fin.cases with
  | zero => exact tendsto_fst
  | succ j => exact (coord_tendsto j).comp tendsto_snd

theorem iterated {f : (Fin (k+1) → ℝ) → ℝ} {g : ℝ → ℝ} {c : ℝ}
    (hf : Tendsto f (positive (k+1)) (𝓝 c))
    (hg : ∀ᶠ t in 𝓝[>] (0:ℝ), Tendsto (fun w => f (Fin.cons t w))
      (positive k) (𝓝 (g t))) :
    Tendsto g (𝓝[>] 0) (𝓝 c) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ht := (Metric.tendsto_nhds.mp (hf.comp (cons_positive k)) (ε/2) (half_pos hε)).curry
  filter_upwards [ht,hg] with t ht hg
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  exact le_of_tendsto (hg.dist (tendsto_const_nhds (x := c))) (ht.mono fun _ h => h.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple
end
