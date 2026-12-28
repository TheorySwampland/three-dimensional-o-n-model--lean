module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Separate.Moment
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Regular
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify.Exponential
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify.Unique
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.GaussianTensor
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Bump

/-!
# Separation of probe-normalized cluster laws

Real magnetic moments on disjoint compact windows distinguish arbitrary
cluster laws in one probe unit. The two laws may come from different
sequences of meshes and no common correlation kernel is assumed.
-/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Separate

open Critical NonGaussian Filter MeasureTheory
open FirstZero (RegularLaw cluster_regular)
open FirstZero.Identify (integrable_eval law_eq)
open OrderedPhase.Flat (mixedMoment_component)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {μ η : FieldLaw 2}

private theorem law_eq_of_moments {M : MomentFamily 2}
    (hm : RepresentsMoments μ M) (hn : RepresentsMoments η M)
    (hu : RegularLaw μ) (hv : RegularLaw η) : μ = η := by
  refine law_eq ?_ (integrable_eval hu) (integrable_eval hv)
  intro f _ n
  suffices mixedMoment μ (fun _ : Fin n => f) = mixedMoment η (fun _ : Fin n => f) by
    simpa only [mixedMoment, Fin.prod_const] using this
  rw [mixedMoment_component (fun l g => (hm n l g).1),
    mixedMoment_component (fun l g => (hn n l g).1)]
  refine Finset.sum_congr rfl fun l _ => ?_
  apply Complex.ofReal_injective
  rw [← Rotation.moment_product hm l, ← Rotation.moment_product hn l]

/-- The same test index is used in both readings, including the spin labels. -/
theorem eq (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hm : μ ∈ clusterLaws ν S p) (hn : η ∈ clusterLaws ν S p)
    (he : ∀ i, read i μ = read i η) : μ = η := by
  obtain ⟨M, hM, hu⟩ := exists_fromMesh hν hS hp hm
  obtain ⟨N, hN, hv⟩ := exists_fromMesh hν hS hp hn
  have h := moments hM hN hu hv hp (cluster_unit hν hS hp hm).2 (cluster_unit hν hS hp hn).2 he
  exact law_eq_of_moments hM (h.symm ▸ hN) (cluster_regular hν hS hp hm)
    (cluster_regular hν hS hp hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Separate
