module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Separate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Compact
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Mesh
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.Compactness.Lindelof

/-! A single sequence of disjoint-window tests distinguishes every pair
of probe-normalized cluster laws. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Record

open Critical Filter MeasureTheory NonGaussian Set TopologicalSpace
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {Q : FieldLaw 2}

private theorem continuous_read (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (i : Separate.Test) :
    Continuous (fun P : ↥(clusterLaws ν S p) => Separate.read i P.val) := by
  let := Equator.clusterLaws_metrizable hν hS hp
  rw [continuous_iff_seqContinuous]
  intro u P hu
  let π (R : FieldLaw 2) := R.map (OrderedPhase.fieldCoordinates (N := 2))
  have hc : Continuous π :=
    ProbabilityMeasure.continuous_map (OrderedPhase.continuous_fieldCoordinates (N := 2))
  have hi : Function.Injective π := fun _ _ h =>
    OrderedPhase.fieldLaw_ext_of_coordinates (congrArg ProbabilityMeasure.toMeasure h)
  exact (Equator.probe_trajectory hν hS hp).transfer hc hi
    (f := Separate.read i) (g := fun t => Separate.read i (law ν S (probeUnit ν S p) (spacing t)))
    (fun t R ht hR => Separate.sync (probe_limit_of_tendsto hν hS hp
      (show Vanishing (spacing ∘ t) from Real.tendsto_exp_neg_atTop_nhds_zero.comp ht) hR) i)
    (fun j => (u j).property) ((hc.tendsto P.val).comp (tendsto_subtype_rng.mp hu))

/-- One countable collection works simultaneously for every pair of cluster laws. -/
theorem separate_all (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    ∃ D : ℕ → Separate.Test, ∀ P ∈ clusterLaws ν S p, ∀ R ∈ clusterLaws ν S p,
      (∀ j, Separate.read (D j) P = Separate.read (D j) R) → P = R := by
  let X := ↥(clusterLaws ν S p)
  let : MetrizableSpace X := Equator.clusterLaws_metrizable hν hS hp
  let : CompactSpace X := isCompact_iff_compactSpace.mp (Equator.clusterLaws_compact hν hS hp)
  let : SecondCountableTopology X := inferInstance
  have : Nonempty Separate.Test :=
    ⟨⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, by intro i; exact i.elim0⟩⟩
  let A : Set (X × X) := {z | z.1 ≠ z.2}
  let U (i : Separate.Test) : Set (X × X) :=
    {z | Separate.read i z.1.val ≠ Separate.read i z.2.val}
  have hopen (i : Separate.Test) : IsOpen (U i) :=
    isOpen_ne_fun ((continuous_read hν hS hp i).comp continuous_fst)
      ((continuous_read hν hS hp i).comp continuous_snd)
  have hcover : A ⊆ ⋃ i, U i := by
    intro z hz
    by_contra hn
    apply hz
    apply Subtype.ext
    refine Separate.eq hν hS hp z.1.property z.2.property fun i => ?_
    by_contra hi
    exact hn (mem_iUnion.mpr ⟨i, hi⟩)
  obtain ⟨D, hD⟩ := (HereditarilyLindelofSpace.isLindelof A).indexed_countable_subcover U hopen hcover
  refine ⟨D, fun P hP R hR he => ?_⟩
  by_contra hne
  let z : X × X := (⟨P, hP⟩, ⟨R, hR⟩)
  have hz : z ∈ A := fun h => hne (congrArg Subtype.val h)
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hD hz)
  exact hj (he j)

theorem separate (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) :
    ∃ D : ℕ → Separate.Test, ∀ P ∈ clusterLaws ν S p,
      (∀ j, Separate.read (D j) P = Separate.read (D j) Q) → P = Q := by
  obtain ⟨D, hD⟩ := separate_all hν hS hp
  exact ⟨D, fun P hP => hD P hP Q hQ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Record
end
