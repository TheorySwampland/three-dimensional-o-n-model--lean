module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Recurrence.Map
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Reading

/-! Selection of a single cycle before realizing its central law.
Measurability is required only for the extra readings and the countable
closed window tests. Every realization of the centre then works for
both physical return filters. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Critical Collision Filter QFTInfra.Foundation
open FirstZero.Return (Tail)
open FirstZero.Orbit (Cycle)
open Reheat (profile)
open IntegerCharge.Growth.Return (Visits Carries Reads)

variable {F : Tail → FieldLaw 2} {D c : ℝ} {s : Schedule D} {q : Cycle}

theorem Family.return_windows (h : Family s F) (hc : 0 < c) (hd : Density D c)
    (he : Visits middle q) (ht : ∀ i, Reads q (Recurrence.test F i))
    {ν : Path} {S : LatticeFamily} {z : UnitFn} {U : Tail}
    (hμ : Snapshot ν S z (normalized (F q.main)) U) :
    let P := F q.main
    let g := fun u => (profile P 1)⁻¹ * profile P u
    ReturnsWith U ν z (normalized P) g (q.radial : Filter ℝ) ∧
      ReturnsWith U ν z (normalized P) g q.far :=
  h.both_on hc hd he ht hμ (fun k _ _ hxy => hμ.mixed_reading k hxy)

theorem Family.choose_with (h : Family s F) (hc : 0 < c) (hd : Density D c)
    {ι : Type} [Countable ι] (f : ι → Tail → ℝ)
    (hf : ∀ i, @Measurable Tail ℝ (borel Tail) _ (f i)) :
    ∃ q : Cycle, Visits middle q ∧ Carries F q ∧ Returns (F q.main) q ∧
      (∀ i, Reads q (f i)) ∧
      ∀ {ν : Path} {S : LatticeFamily} {z : UnitFn} {U : Tail},
        Snapshot ν S z (normalized (F q.main)) U →
        let P := F q.main
        let g := fun u => (profile P 1)⁻¹ * profile P u
        ReturnsWith U ν z (normalized P) g (q.radial : Filter ℝ) ∧
          ReturnsWith U ν z (normalized P) g q.far := by
  let a := Sum.elim (Recurrence.test F) f
  have ha (i : Recurrence.Index ⊕ ι) : @Measurable Tail ℝ (borel Tail) _ (a i) := by
    cases i with
    | inl i => exact Recurrence.measurable_test h hc hd i
    | inr i => exact hf i
  obtain ⟨q,hv,hcarr,hr,ht⟩ := h.choose hc hd a ha
  refine ⟨q,hv,hcarr,hr,fun i => ht (.inr i),?_⟩
  intro ν S z U hμ
  exact h.return_windows hc hd hv (fun i => ht (.inl i)) hμ

theorem Family.choose_windows (h : Family s F) (hc : 0 < c) (hd : Density D c) :
    ∃ q : Cycle, Visits middle q ∧ Carries F q ∧ Returns (F q.main) q ∧
      ∀ {ν : Path} {S : LatticeFamily} {z : UnitFn} {U : Tail},
        Snapshot ν S z (normalized (F q.main)) U →
        let P := F q.main
        let g := fun u => (profile P 1)⁻¹ * profile P u
        ReturnsWith U ν z (normalized P) g (q.radial : Filter ℝ) ∧
          ReturnsWith U ν z (normalized P) g q.far := by
  obtain ⟨q,hv,hcarr,hr,ht⟩ :=
    h.choose hc hd (Recurrence.test F) (Recurrence.measurable_test h hc hd)
  refine ⟨q,hv,hcarr,hr,?_⟩
  intro ν S z U hμ
  exact h.return_windows hc hd hv ht hμ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
