module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Fixed
import Mathlib.Tactic.Linarith

/-! The same probe reads the exponent of every fixed law. One unit of
logarithmic time multiplies the mesh by exp(-1). The cell volume has
already been included in the probe gain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law

open Critical Critical.Interaction MeasureTheory NonGaussian Orbit
open Selection.Speed (spacing)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {μ : FieldLaw 2} {Δ : ℝ}

def dimension (p : RealTest) (μ : FieldLaw 2) : ℝ :=
  -Real.log (gain p (spacing 1) μ)

theorem dimension_eq (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hd : Scales μ Δ) :
    dimension p μ = Δ := by
  rw [dimension, gain_eq_rpow hν hS hp hμ hd, Real.rpow_def_of_pos (spacing 1).property,
    Real.log_exp]
  simp only [spacing, Real.log_exp, neg_mul, one_mul, neg_neg]

theorem scales_iff (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ fixed (clusterLaws ν S p) (timeAct p)) :
    Scales μ Δ ↔ dimension p μ = Δ := by
  refine ⟨dimension_eq hν hS hp hμ.1, fun he => ?_⟩
  obtain ⟨d, hd⟩ := scales_of_timeAct_eq hν hS hp hμ.1 hμ.2
  rw [← he, dimension_eq hν hS hp hμ.1 hd]
  exact hd

/-- On an equality orbit it is enough to identify a scaling exponent
at equality of the axis window. This gives rigidity for all real times. -/
theorem axis_of_scales (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) {δ D : FieldLaw 2 → ℝ} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn D (clusterLaws ν S p))
    (hm : ∀ P ∈ equality (clusterLaws ν S p) (timeAct p) δ, D P ≤ D (timeAct p r P))
    (he : ∀ P ∈ equality (clusterLaws ν S p) (timeAct p) δ, D (timeAct p r P) = D P →
      ∃ d : ℝ, Scales P d) : Axis (clusterLaws ν S p) (timeAct p) δ D r :=
  ⟨hr, hc, hm, fun P hP h => (fixed_iff_scales hν hS hp hP.1).mpr (he P hP h)⟩

/-- Identify the axis reading at each fixed law from the scaling
exponent supplied by the equality case, without choosing a common exponent. -/
theorem axis_reading (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) {m δ D : FieldLaw 2 → ℝ} {r : ℝ}
    (hi : Increment (clusterLaws ν S p) (timeAct p) m δ)
    (he : ∀ P ∈ equality (clusterLaws ν S p) (timeAct p) δ, D (timeAct p r P) = D P →
      Scales P ((3 - D P) / 2))
    (hμ : μ ∈ fixed (clusterLaws ν S p) (timeAct p)) :
    D μ = 3 - 2 * dimension p μ := by
  have hd := (scales_iff hν hS hp hμ).mp
    (he μ (hi.fixed_subset_equality hμ) (congrArg D (hμ.2 r)))
  linarith only [hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law
end
