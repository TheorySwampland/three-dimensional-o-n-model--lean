module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Difference.Radial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Difference.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Summation.Joint

/-!
# Measuring a split slot against the other insertions

The width of one slot may vary freely. The measuring functional is
fixed for this variation, with polynomial cost in the inverse widths
of the remaining slots. All constants are uniform in the parameter.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Difference

open Filter Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Insertion.Radial Fixed.Construction
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a r : ℝ}
    {ι X E : Type*} [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : ι → ℝ} {C : ℝ} {d : ℕ} {F : (ι → ℝ) → X → E}

abbrev MagneticSpace (K : Kernel 2) (Δ : ℝ) := Space (magneticExtension K) Δ

structure Rows (F : (ι → ℝ) → X → E) (K : Kernel 2) (Δ a : ℝ)
    (b : ι → ℝ) (C : ℝ) (d : ℕ) : Prop where
  positive : 0 < a
  cost : 0 ≤ C
  weights : ∀ i, 0 ≤ b i
  row : ∀ (i : ι) (w : ι → ℝ) (N : ℕ), (∀ j, j ≠ i → w j ∈ Set.Icc (width a N) (2*a)) →
    ∀ x : X, ∃ (u : ℝ → MagneticSpace K Δ) (T : MagneticSpace K Δ →L[ℝ] E),
      Expansion.Propagates (magneticExtension K) Δ (b i) (2*a) u ∧
      ‖T‖ * ‖u (2*a)‖ ≤ C * 2 ^ (N * d) ∧
      ∀ t : ℝ, 0 < t → t ≤ 2*a → F (Function.update w i t) x = T (u t)

open Summation (UnitBand widths widths_pos widths_le)

def sampled (F : (ι → ℝ) → X → E) (a : ℝ) (n : ι → ℕ) (p : (ι → UnitBand a) × X) : E :=
  F (widths n p.1) p.2

omit [DecidableEq ι] in
theorem widths_lower (ha : 0 < a) {n : ι → ℕ} {k : ℕ} (hn : ∀ i, n i ≤ k)
    (p : ι → UnitBand a) (i : ι) : width a k ≤ widths n p i := by
  unfold widths width
  exact div_le_div₀ (ha.trans_le (p i).property.1).le (p i).property.1
    (by positivity) (pow_le_pow_right₀ (by norm_num) (hn i))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Difference
end
