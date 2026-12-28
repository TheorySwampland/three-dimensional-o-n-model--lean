module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.ThreeBox
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis

/-! Integration against the two magnetization probes commutes with the
three-element orbit expansion. The local stress can be integrable and unbounded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open ContactGrid
open scoped Topology
open NonGaussian

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {p : Part} {X Y : Observable}

/-- One rotated copy of the probe, with its two magnetic legs. -/
def orientation (X : Observable) (k : Fin 3) : Observable :=
  fun σ => X (σ ∘ signedPermutation (facePermutation k) (direction ∘ fun _ => true))

theorem orientation_integrable (hν : IsFreeBoundaryState betaChi ν) (hX : Integrable X ν.toMeasure)
    (x : Sites) (k : Fin 3) (z : Spacing → Spacing) (b : Spacing) (l : Colors) :
    Integrable (fun σ => orientation X k (QFTInfra.Lattice.MaximalCorrelation.translate (x 0) σ) *
      spinWord z b l (Fin.tail x) σ) ν.toMeasure := by
  have h := (Threshold.reflected hν).1
  have hp := (h.cubic (facePermutation k) (direction ∘ fun _ => true)
    (fun _ => Or.inl rfl)).comp (h.stationary (x 0))
  obtain ⟨hm, C, hC⟩ := spinWord_bounded z b l (Fin.tail x)
  exact (hp.integrable_comp_of_integrable hX).mul_bdd hm.aestronglyMeasurable
    (Eventually.of_forall fun σ => (Real.norm_eq_abs _).trans_le (hC σ))

theorem wordAt_orbit (hν : IsFreeBoundaryState betaChi ν) (hX : Integrable X ν.toMeasure)
    (z : Spacing → Spacing) (b : Spacing) (l : Colors) (p : Part) (A : Tensor) (x : Sites) :
    wordAt ν z b l (orbitSum A p X) x =
      ∑ k : Fin 3, orbitWeight A p k * wordAt ν z b l (orientation X k) x := by
  simp only [wordAt, orbitSum, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · simp only [orientation, integral_const_mul]
  · intro k _
    exact (orientation_integrable hν hX x k z b l).const_mul (orbitWeight A p k)

theorem wordAt_orbit_sub (hν : IsFreeBoundaryState betaChi ν)
    (hX : Integrable X ν.toMeasure) (hY : Integrable Y ν.toMeasure)
    (z : Spacing → Spacing) (b : Spacing) (l : Colors) (p : Part) (A : Tensor) (x : Sites) :
    wordAt ν z b l (orbitSum A p (X - Y)) x =
      wordAt ν z b l (orbitSum A p X) x - wordAt ν z b l (orbitSum A p Y) x := by
  rw [wordAt_orbit hν (hX.sub hY), wordAt_orbit hν hX, wordAt_orbit hν hY,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_sub]
  apply congrArg (orbitWeight A p k * ·)
  rw [wordAt, wordAt, wordAt, ← integral_sub (orientation_integrable hν hX x k z b l)
    (orientation_integrable hν hY x k z b l)]
  simp only [orientation, Pi.sub_apply, sub_mul]

theorem test_compact (u : Test) (p : Part) (l : Colors) (t : Index) :
    HasCompactSupport (test u p l t) :=
  compact_testWeight u.compact_magnetic (u.isWindow p) _ _ _

theorem test_continuous (u : Test) (p : Part) (l : Colors) (t : Index) :
    Continuous (test u p l t) :=
  continuous_testWeight (u.isWindow p) continuous_const _ _ _

theorem test_separated (u : Test) (p : Part) (l : Colors) (t : Index) :
    ∀ y ∈ tsupport (test u p l t), Function.Injective y :=
  distinctSupport_of_windows u.compact_magnetic (u.isWindow p) (u.separated p) l t

theorem measured_sub (hν : IsFreeBoundaryState betaChi ν) (hX : Integrable X ν.toMeasure)
    (hY : Integrable Y ν.toMeasure) (z : Spacing → Spacing) (n : ℕ) (u : Test) (p : Part) :
    measured ν z n u p (X - Y) = measured ν z n u p X - measured ν z n u p Y := by
  rw [measured, measured, measured, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hc := test_compact u p l t
  rw [gridSum, gridSum, gridSum, ← (summable_weight _ hc _).tsum_sub (summable_weight _ hc _)]
  refine tsum_congr fun x => ?_
  rw [wordAt_orbit_sub hν hX hY, mul_sub, mul_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response
end
