module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Spin
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! A local spin representative of the scalar trace. To approximate
a reading one may move to any positive fraction of the observation
distance, with constants depending on the requested precision. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace

open Critical NonGaussian MeasureTheory Filter
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology

structure Mirror (ν : ProbabilityMeasure (SpinConfiguration 2)) where
  axis : Normal
  level : ℤ
  trace : Side ν axis level

namespace Mirror

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (X : ℕ → Mirror ν)

/-- A single reflected spin covariance at the reference separation. -/
def reading (j : ℕ) : ℝ := (X j).trace.square (j + 1)

def band (hν : IsFreeBoundaryState betaChi ν) (j : ℕ) : Band :=
  (X j).trace.band hν (j + 1)

theorem heat (hν : IsFreeBoundaryState betaChi ν) (j : ℕ) :
    (band X hν j).heat = reading X j :=
  (X j).trace.heat hν _

/-- The comparison reading Y may depend on the cutoff, the test and
the lattice. Both bounds use reflected squares at positive distance
when k is positive. -/
def Reads (r : ℕ → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ s in atTop, ∃ (d : ℕ) (B : ℝ), 0 ≤ B ∧ ∀ᶠ j in atTop,
    ∃ (m k : ℕ) (Y : Side ν (X j).axis (X j).level),
      j + 1 ≤ m * d ∧ (X j).trace.square k ≤ B ∧ Y.square (m + k) ≤ B ∧
      |r s j - (X j).trace.covariance Y (m + k)| ≤ ε

theorem Reads.approximates {X : ℕ → Mirror ν} {r : ℕ → ℕ → ℝ} (h : Reads X r)
    (hν : IsFreeBoundaryState betaChi ν) : Approximates (band X hν) r := by
  intro ε hε
  filter_upwards [h _ (half_pos hε)] with s hs
  obtain ⟨d, B, hB, hlate⟩ := hs
  have ht : Tendsto (fun R : ℝ => B ^ 2 * Real.exp (-R)) atTop (𝓝 0) := by
    simpa only [mul_zero] using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (B ^ 2)
  obtain ⟨R, hR⟩ := (ht.eventually_le_const (sq_pos_of_pos (half_pos hε))).exists
  refine ⟨R * d, B * Real.exp (R * d), ?_⟩
  filter_upwards [hlate] with j hj
  obtain ⟨m, k, Y, hg, hx, hy, he⟩ := hj
  have hu := ((X j).trace.bound Y hν hg hx hy R).trans (add_le_add le_rfl hR)
  obtain ⟨v, hn, hl, hv⟩ := (band X hν j).approximate (R * d)
    (mul_nonneg hB (Real.exp_pos _).le) (half_pos hε) hu
  refine ⟨v, hn, hl, ?_⟩
  exact (abs_sub_le _ _ _).trans ((add_le_add he hv).trans_eq (add_halves ε))

end Mirror
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace
end
