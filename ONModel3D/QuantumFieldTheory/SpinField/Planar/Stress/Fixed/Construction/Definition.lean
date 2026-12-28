module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Definition.Continuum

/-!
# A lattice realization of the continuum XY stress tensor

The two cubic representations use different antipodal three-point functions.
The measured functions remain part of the calibration even when their
limits can replace them in the lattice observables. See T22, T23 and T27
in xy-cft/result.md and S1–S2 in xy-stress/unit.md.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open QFTInfra.CFT QFTInfra.Foundation
open Critical Critical.Interaction Scaling Filter MeasureTheory
open scoped Topology

/-- The old stencil labels and the continuum labels refer to the same
magnetization components and the same tensor polarizations. -/
def continuumLabel : Label → Fin 2 ⊕ Tensor
  | .spin i => .inl i
  | .tensor A => .inr A

/-- The mixed correlations used in the lattice limits are obtained by
relabeling G. No second family of continuum correlators is chosen. -/
def correlations (G : ScalarStressKernel 2 (Fin 2)) : Correlations :=
  fun n l => G n (continuumLabel ∘ l)

variable (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (z : Spacing → Spacing) (μ : FieldLaw 2) (K : Kernel 2) (Δ B : ℝ)
    (G : ScalarStressKernel 2 (Fin 2)) (T : Insertion) (D : Calibration)

/-- Simultaneous convergence at distinct points, with finite differences,
and convergence of one smeared stress tensor with overlapping tests.
The choices of observables, widths and spacings come after G and T. -/
def HasLatticeLimits : Prop :=
  ∀ a : ℕ → Spacing, Vanishing a →
    Separated ν Δ B z D (correlations G) a ∧ Contact ν S Δ B z D T a

/-- The calibrated lattice observables produce the stress tensor of the
specified magnetization field. The fourth moment is exactly K at order four. -/
structure IsLatticeStressTensor : Prop where
  continuum : IsConformalStressTensor μ K Δ B G T
  calibrated : Calibrated ν Δ B z D
  reads : Reads μ Δ B (K 4) (correlations G)
  limits : HasLatticeLimits ν S z Δ B G T D

/-- Use the limiting constants only in the observable formulas. Fixed
widths and the coefficients of local observables are unchanged. -/
def constantNormalization (D : Calibration) (l : Part → ℝ) : Calibration :=
  { D with factor := fun c _ => l c }

/-- For the original calibration, the measured functions converge. With
the limiting constants in the lattice formulas, all limits remain the same. -/
structure HasConstantNormalization (l : Part → ℝ) : Prop where
  positive : ∀ c, 0 < l c
  convergence : ∀ c, Tendsto (D.factor c) atTop (𝓝 (l c))
  limits : HasLatticeLimits ν S z Δ B G T (constantNormalization D l)

variable {ν S z μ K Δ B G T D}

/-- For a fixed calibration the two limiting constants are unique. This
does not compare calibrations using different reference stencils. -/
theorem HasConstantNormalization.unique {l l' : Part → ℝ}
    (h : HasConstantNormalization ν S z Δ B G T D l)
    (h' : HasConstantNormalization ν S z Δ B G T D l') : l = l' :=
  funext fun c => tendsto_nhds_unique (h.convergence c) (h'.convergence c)

/-- The constants are the limits of the actual antipodal ratios for the
two chosen reference observables. -/
theorem IsLatticeStressTensor.antipodal_limit
    (h : IsLatticeStressTensor ν S z μ K Δ B G T D) {l : Part → ℝ}
    (h' : HasConstantNormalization ν S z Δ B G T D l) (c : Part) :
    Tendsto (antipodal ν Δ c (template Δ B z (D.base c) (polarization c)))
      atTop (𝓝 (l c)) := by
  obtain ⟨_, _, hc⟩ := h.calibrated
  exact (h'.convergence c).congr' (hc c).2.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
