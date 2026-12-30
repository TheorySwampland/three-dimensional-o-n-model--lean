module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Apply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Clump.Signed.Move
import Mathlib.Tactic.Linarith

/-! Use the sum of the two masses throughout. A local event on a
translated subword has exactly its cylinder probability. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

open Finset MeasureTheory Reference
open Meet.Reading (project record)
open Recovery.Letter (Word)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] {S : Finset Site}

/-- The two probabilities together, without the averaging factor. -/
def both (p q : Letters A) (S : Finset Site) (U : Set (↥S → A)) : ℝ :=
  chance p S U + chance q S U

theorem both_eq (p q : Letters A) (U : Set (↥S → A)) :
    both p q S U = ∑ x with x ∈ U, (entries p S x + entries q S x) := by
  rw [sum_add_distrib]
  rfl

theorem both_mono (p q : Letters A) {U V : Set (↥S → A)} (h : U ⊆ V) :
    both p q S U ≤ both p q S V := add_le_add (chance_mono _ h) (chance_mono _ h)

theorem both_log (p q : Letters A) (t : ℝ) :
    both p q S {x | t < |Real.log (entries p S x / entries q S x)|} ≤ (record p q S).mass t := by
  rw [both_eq]
  refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_)
    (fun _ _ _ => add_nonneg measureReal_nonneg measureReal_nonneg)
  have he : t < |Real.log (entries p S x / entries q S x)| := (mem_filter.mp hx).2
  exact mem_filter.mpr ⟨mem_univ _, fun h => he.not_ge h.2.2⟩

variable [MeasurableSingletonClass A]

theorem chance_real (p : Letters A) (U : Set (↥S → A)) :
    chance p S U = p.toMeasure.real (cylinder S U) := by
  let Γ := univ.filter (· ∈ U)
  have he : (Γ : Set (↥S → A)) = U := by ext x; simp [Γ]
  have hs := sum_measureReal_preimage_singleton (μ := p.toMeasure) Γ
    (f := S.restrict (π := fun _ : Site => A))
    (fun x _ => Meet.Reading.measurable_event S x) (fun _ _ => measure_ne_top _ _)
  rw [he] at hs
  exact hs

theorem chance_union (p : Letters A) (U V : Set (↥S → A)) :
    chance p S (U ∪ V) ≤ chance p S U + chance p S V := by
  rw [chance_real, chance_real, chance_real, cylinder, Set.preimage_union]
  exact measureReal_union_le _ _

theorem both_union (p q : Letters A) (U V : Set (↥S → A)) :
    both p q S (U ∪ V) ≤ both p q S U + both p q S V := by
  unfold both
  rw [add_add_add_comm (chance p S U)]
  exact add_le_add (chance_union p U V) (chance_union q U V)

theorem chance_family {ι : Type*} (p : Letters A) (I : Finset ι)
    (U : ι → Set (↥S → A)) :
    chance p S (⋃ i ∈ I, U i) ≤ ∑ i ∈ I, chance p S (U i) := by
  simp_rw [chance_real, cylinder, Set.preimage_iUnion]
  exact measureReal_biUnion_finset_le _ _

theorem both_family {ι : Type*} (p q : Letters A) (I : Finset ι)
    (U : ι → Set (↥S → A)) :
    both p q S (⋃ i ∈ I, U i) ≤ ∑ i ∈ I, both p q S (U i) := by
  simp only [both, sum_add_distrib]
  exact add_le_add (chance_family p I U) (chance_family q I U)

variable [Nonempty A] {m n R : ℕ} {p q : Letters A} {T : Word A m → ℝ}
    {θ δ : ℝ}

def fault (p q : Letters A) (T : Word A m → ℝ) (θ δ : ℝ) (i : Site) : Set (Word A R) :=
  {x | badPoint (logAt p q m x) (fun j => T (slice j m x)) θ δ i}

theorem chance_fault (P : Letters A) {i : Site} (hi : i ∈ box n) (hr : n + m ≤ R) :
    chance P (box R) (fault p q T θ δ i) = P.toMeasure.real
      (cylinder (StatisticalMechanics.move i (box m)) (Clump.badAt p q m T θ δ i)) := by
  rw [chance_real]
  refine congrArg _ (Set.ext fun x => ?_)
  have hs : StatisticalMechanics.move i (box m) ⊆ box R :=
    fun _ hx => Critical.Cut.box_subset hr (Carrier.translated_box_mem hi hx)
  change slice i m ((box R).restrict x) ∈ Clump.badWord p q m T θ δ ↔ _
  rw [slice_shift hs]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
