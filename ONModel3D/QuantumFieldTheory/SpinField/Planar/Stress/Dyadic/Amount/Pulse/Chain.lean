module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Split

/-! Split conditional information into two true-window terms and a residual channel term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ProbabilityTheory ENNReal

open StatisticalMechanics.PhaseDiagram.XY.Current (localKL)

variable {Z A B Q P : Type} [MeasurableSpace Z] [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace Q] [MeasurableSpace P]

variable [StandardBorelSpace Q] [Nonempty Q] [StandardBorelSpace P] [Nonempty P]

/-- Relative entropy of the two discarded parts of the report,
conditioned on the public record. -/
def residual (M : Measure (View Z A B Q × P)) (l : Kernel Z B) : ℝ≥0∞ :=
  localKL M.fst.fst (l.comap Prod.fst measurable_fst)

/-- Given the public record and the outer residual, reveal the inner residual. -/
def outerCost (M : Measure (View Z A B Q × P)) (q : Kernel (Z × B) Q) : ℝ≥0∞ :=
  localKL M.fst (q.comap right measurable_right)

/-- Given the public record and the inner residual, reveal the outer
residual and the outer spins. -/
def innerCost (M : Measure (View Z A B Q × P)) (p : Kernel (Z × A) P) : ℝ≥0∞ :=
  localKL M (p.comap left measurable_left)

/-- The kernel tested in the retained public record need not depend on
either hidden residual or on the exterior spins. -/
def visible (M : Measure (View Z A B Q × P)) (η : Kernel Z P) : ℝ≥0∞ :=
  localKL (M.map (Prod.map keep id)) (η.comap Prod.fst measurable_fst)

variable (M : Measure (View Z A B Q × P)) [IsFiniteMeasure M]
    (μ : Measure Z) [IsFiniteMeasure μ]
    (k : Kernel Z A) (l : Kernel Z B) (q : Kernel (Z × B) Q) (p : Kernel (Z × A) P)
    [IsMarkovKernel k] [IsMarkovKernel l] [IsMarkovKernel q] [IsMarkovKernel p]

/-- Forgetting the two unreported residuals never costs more than the
two one-sided errors and the conditional dependence of the residuals. -/
theorem chain (h : M.fst.fst.fst = μ ⊗ₘ k) :
    visible M (k ⊗ₖ p).snd ≤ residual M l + outerCost M q + innerCost M p := by
  have hd := klDiv_map_le M (outside μ k l q ⊗ₘ p.comap left measurable_left)
    (measurable_keep.prodMap (measurable_id (α := P)))
  rw [collapse] at hd
  refine (marginal_le _ _ _).trans (hd.trans_eq ?_)
  rw [split]
  unfold outside
  rw [split, ← h]
  rfl

theorem visible_le (h : M.fst.fst.fst = μ ⊗ₘ k) {d : ℝ} (_hd : 0 ≤ d)
    (h₁ : residual M l ≤ ENNReal.ofReal (d^2 / 6))
    (h₂ : outerCost M q ≤ ENNReal.ofReal (d^2 / 6))
    (h₃ : innerCost M p ≤ ENNReal.ofReal (d^2 / 6)) :
    visible M (k ⊗ₖ p).snd ≤ ENNReal.ofReal (d^2 / 2) := by
  refine (chain M μ k l q p h).trans ((add_le_add (add_le_add h₁ h₂) h₃).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse
end
