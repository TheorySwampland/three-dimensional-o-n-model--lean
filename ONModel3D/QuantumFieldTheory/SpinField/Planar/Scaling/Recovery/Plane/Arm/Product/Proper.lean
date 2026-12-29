module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Proper.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Section

/-! Agreement of null events for proper subsets of the coordinates.
At each step one slot is sampled from its conditional law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product

open MeasureTheory ProbabilityTheory
open scoped Classical

variable {ι C X : Type*} [DecidableEq ι]


variable [Fintype ι] [MeasurableSpace C] [MeasurableSpace X]

namespace Chart

variable (q : Chart ι C X) (π : Measure (C × (ι → X))) [IsProbabilityMeasure π]

/-- Equivalence of the two null ideals for one resampling, provided a
distinct hole is not read. -/
def Omission : Prop :=
  ∀ (i j : ι), i ≠ j → ∀ S, MeasurableSet S → Omit j S →
    (π S = 0 ↔ q.refresh i π S = 0)

omit [DecidableEq ι] in
private theorem base_null (hπ : π.fst = q.base) (S : Set (C × (ι → X)))
    (hS : MeasurableSet S) (hu : Uses ∅ S) :
    π S = 0 ↔ q.law S = 0 := by
  obtain ⟨z, _⟩ := Filter.nonempty_of_mem (Filter.univ_mem (f := ae π))
  let A : Set C := {c | (c, z.2) ∈ S}
  have hA : MeasurableSet A :=
    hS.preimage (measurable_id.prodMk measurable_const)
  have ha : Prod.fst ⁻¹' A = S := by
    ext w
    exact hu w.1 z.2 w.2 (fun _ hi => (Finset.notMem_empty _ hi).elim)
  have hq : q.law.fst = q.base := Measure.fst_compProd _ _
  change π.map Prod.fst = q.base at hπ
  change q.law.map Prod.fst = q.base at hq
  rw [← ha, ← Measure.map_apply measurable_fst hA,
    ← Measure.map_apply (μ := q.law) measurable_fst hA, hπ, hq]

theorem proper_null (hπ : π.fst = q.base) (ho : q.Omission π) (j : ι)
    (J : Finset ι) (hj : j ∉ J) (S : Set (C × (ι → X)))
    (hS : MeasurableSet S) (hu : Uses J S) :
    π S = 0 ↔ q.law S = 0 := by
  induction J using Finset.induction_on generalizing S with
  | empty => exact q.base_null π hπ S hS hu
  | @insert i J _ ih =>
      have hij : i ≠ j := fun h => hj (Finset.mem_insert.mpr (.inl h.symm))
      have hn : j ∉ J := fun h => hj (Finset.mem_insert_of_mem h)
      rw [ho i j hij _ hS (hu.omitted hj), ← q.extension_null i S π hS,
        ih hn _ (q.measurable_extension i S hS) (q.uses_extension i S hu),
        q.extension_null i S q.law hS, q.refresh_law]

theorem marginal (hπ : π.fst = q.base) (ho : q.Omission π) {I : Set ι} (hI : I.Nonempty) :
    π.map (drop I) ≪ q.base.compProd (q.rows Iᶜ) ∧
    q.base.compProd (q.rows Iᶜ) ≪ π.map (drop I) := by
  obtain ⟨j, hj⟩ := hI
  have hn (s : Set (C × (↥(Iᶜ) → X))) (hs : MeasurableSet s) :
      π.map (drop I) s = 0 ↔ q.base.compProd (q.rows Iᶜ) s = 0 := by
    rw [← (q.drop_preserving I).map_eq, Measure.map_apply (measurable_drop I) hs,
      Measure.map_apply (measurable_drop I) hs]
    refine q.proper_null π hπ ho j (Iᶜ : Set ι).toFinset (by simpa using hj)
      _ (hs.preimage (measurable_drop I)) ?_
    intro c x y h
    have he : drop I (c, x) = drop I (c, y) := by
      exact Prod.ext rfl (funext fun i => h i.val (Set.mem_toFinset.mpr i.property))
    exact iff_of_eq (congrArg (· ∈ s) he)
  exact ⟨Measure.AbsolutelyContinuous.mk fun s hs => (hn s hs).mpr,
    Measure.AbsolutelyContinuous.mk fun s hs => (hn s hs).mp⟩

theorem positive_of_omission (hπ : π.fst = q.base) (ho : q.Omission π)
    (hp : π ≪ q.law.restrict q.event) {I : Set ι} (hI : I.Nonempty) :
    q.Positive I :=
  q.positive I ((q.marginal π hπ ho hI).2.trans (hp.map (measurable_drop I)))

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product
end
