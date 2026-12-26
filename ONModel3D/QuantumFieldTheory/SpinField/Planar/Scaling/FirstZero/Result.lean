module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify.Global
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify.Power
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify.Exponential
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify.Unique

/-! The local first parameter determines the law of every cluster
in a common two-point unit. This identifies the full-mesh limit. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero

open Critical NonGaussian MeasureTheory QFTInfra.Foundation

/-- In any nonempty bounded open set, the leading zero near one fixed
source detects existence of a nonzero full limit in some positive unit. -/
theorem full_limit_iff_local_convergence
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (p : RealTest) (hp : GaussianProbe p)
    (D : Set (Point 2)) (hD : IsOpen D) (hb : Bornology.IsBounded D) (hne : D.Nonempty)
    (A : Source) (hA : SupportedIn D A) :
    HasFullLimit ν S ↔ LocalConvergence ν S p D A := by
  -- The compact supports suffice for the recovery even on a larger open set.
  have _bounded := hb
  refine ⟨local_of_full hν hS hp.ne_zero hA, ?_⟩
  intro hl
  obtain ⟨Δ,d,h,hg⟩ := grid_of_local hν hS hp hD hne hA hl
  have he := Identify.agreement h hS hp.ne_zero hg hD hne hA hl
  refine Orbit.full_of_cluster (d := d) hν hS hp.ne_zero ?_
  intro μ hm η hn
  have hr := Orbit.regular_cluster hν hS hp.ne_zero hm
  have hs := Orbit.regular_cluster hν hS hp.ne_zero hn
  exact Identify.law_eq ((he μ hm η hn).power hr hs) (Identify.integrable_eval hr)
    (Identify.integrable_eval hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero
