module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Parametric

/-! Averaging over the original pinned spins and bottom table
recovers exactly the sum of weighted second moments for a single
combined table. The two precision multipliers may vary independently. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

noncomputable section

open NonGaussian.Bridge NonGaussian.Bridge.Prediction
open MeasureTheory StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.LayerBridge.Capacity (splice)
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)
open Stress.Fixed.Construction.Posterior
variable {I E K L R : Type} [Fintype I] [Fintype E] [DecidableEq I]
    [Fintype K] [Fintype L] [Fintype R]
namespace Channel
variable (A : Channel I K) (B : Channel I L) (C : Channel I R)
    (g : NonGaussian.Bridge.Graph I E) (S : Finset I) (ξ : I → Spin 2) (y : K → ℝ)


def line (h k : ℝ) := (B.scale (Real.sqrt h)).join (C.scale (Real.sqrt k))

def contribution (h k : ℝ) (i : L) (j : R) (p : Data I K) :=
  Precision.cross (A.family g S p) ((B.line C h k).test S p) (B.test S p i) (C.test S p j)

variable (h k : ℝ) (i : L) (j : R)

theorem contribution_meas : Measurable (A.contribution B C g S h k i j) :=
  Precision.measurable_cross_family (A.family g S) (A.measurable_family g S)
    (S := (B.line C h k).test S) (X := fun p => B.test S p i) (Y := fun p => C.test S p j)
    ((B.line C h k).measurable_test S) (B.measurable_test S i) (C.measurable_test S j)

theorem contribution_le (p : Data I K) :
    |A.contribution B C g S h k i j p| ≤ (B.amp i * C.amp j)^2 * 2^2 := by
  let U := B.line C h k
  let f := fun z => |(A.join U).cov g S p.1 (Sum.elim p.2 z)
    (B.color i) (C.color j) (B.atSite i) (C.atSite j)|^2
  let μ := Heat.observed (A.posterior g S p.1 p.2) (U.input S p.1) 1
  have hm : IsProbabilityMeasure μ :=
    Heat.probability_observed _ (U.input_cont S p.1).measurable _
  have hz := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := (2:ℝ)^2)
    (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]
      unfold f
      rw [abs_pow,abs_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((A.join U).cov_bound ..) 2)
  rw [Real.norm_eq_abs,probReal_univ,mul_one] at hz
  have he : A.contribution B C g S h k i j p =
      (B.amp i * C.amp j)^2 * ∫ z, f z ∂μ :=
    A.conditional_cross U g S p.1 p.2 (B.color i) (C.color j)
      (B.atSite i) (C.atSite j) (B.amp i) (C.amp j)
  rw [he, abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left hz (sq_nonneg _)

theorem contribution_integrable : Integrable (A.contribution B C g S h k i j)
    (A.joint g S).toMeasure :=
  (show Bounded (A.contribution B C g S h k i j) from
    ⟨A.contribution_meas B C g S h k i j,_,A.contribution_le B C g S h k i j⟩).integrable _

theorem contribution_eq :
    (∫ p, A.contribution B C g S h k i j p ∂(A.joint g S).toMeasure) =
      (B.amp i * C.amp j)^2 * (A.join (B.line C h k)).moment g S
        (B.color i) (C.color j) (B.atSite i) (C.atSite j) 2 := by
  rw [A.average_joint g S (A.contribution_meas B C g S h k i j)
    (A.contribution_le B C g S h k i j),moment,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  exact A.cross_read (B.line C h k) g S ξ (B.color i) (C.color j)
    (B.atSite i) (C.atSite j) (B.amp i) (C.amp j)

def total (h k : ℝ) :=
  ∑ i, ∑ j, (B.amp i * C.amp j)^2 * (A.join (B.line C h k)).moment g S
    (B.color i) (C.color j) (B.atSite i) (C.atSite j) 2

theorem total_eq :
    (∫ p, Precision.total (A.family g S p) (B.test S p) (C.test S p) h k
      ∂(A.joint g S).toMeasure) = A.total B C g S h k := by
  have he (p : Data I K) :
      Precision.total (A.family g S p) (B.test S p) (C.test S p) h k =
        ∑ i, ∑ j, A.contribution B C g S h k i j p := by
    have he : Precision.two (B.test S p) (C.test S p) h k = (B.line C h k).test S p :=
      B.two_scalar C S p.1 h k
    simp only [Precision.total,contribution,he]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _
    (fun j _ => A.contribution_integrable B C g S h k i j)),total]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => A.contribution_integrable B C g S h k i j)]
  exact Finset.sum_congr rfl fun j _ => A.contribution_eq B C g S h k i j

end Channel

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
