module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Average

/-! After conditioning on the true pins and on the bottom table,
the average two-panel information is controlled by the averaged
cross terms, uniformly in both precisions. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

noncomputable section

open MeasureTheory
open Stress.Fixed.Construction.Posterior
variable {I E K L R : Type} [Fintype I] [Fintype E] [DecidableEq I]
    [Fintype K] [Fintype L] [Fintype R]
namespace Channel
variable (A : Channel I K) (B : Channel I L) (C : Channel I R)
    (g : NonGaussian.Bridge.Graph I E) (S : Finset I)

def info :=
  ∫ p, Precision.information (A.family g S p) (B.test S p) (C.test S p) 1 1
    ∂(A.joint g S).toMeasure

theorem info_le {D : ℝ}
    (hd : ∀ h ∈ Set.Icc (0:ℝ) 1, ∀ k ∈ Set.Icc (0:ℝ) 1, A.total B C g S h k ≤ D) :
    A.info B C g S ≤ D / 2 := by
  refine Precision.average_le_family (A.joint g S).toMeasure (A.family g S)
    (A.measurable_family g S) (A := B.test S) (B := C.test S)
    (fun p => B.scalar_cont S p.1) (fun p => C.scalar_cont S p.1)
    (B.measurable_test S) (C.measurable_test S)
    (B.test_bounded S) (C.test_bounded S) (fun h hh k hk => ?_)
  rw [A.total_eq]
  exact hd h hh k hk

end Channel

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
