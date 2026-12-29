module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Many.Coordinates
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Refinement.Agree

/-! A many-hole chart read through a two-hole chart of two groups of holes. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open Set MeasureTheory Filter ProbabilityTheory
open Critical
open Planar.Recovery.Plane (space)
open Planar.Recovery.Plane.Arm.Product (Chart Code Records)
open UniqueCFT.Entropy.PulseWord.Algebra (anti)
open scoped Classical

variable {ι : Type} [Fintype ι] {μ : FieldLaw 2}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {h : ι → Set ℂ} {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H}
    {j : space μ →ₗᵢ[ℂ] H}

/-- The union of a group of holes. -/
@[expose] def group (h : ι → Set ℂ) (I : Set ι) : Set ℂ := ⋃ i ∈ I, h i

/-- The side of a two-hole chart on which each hole lies. -/
@[expose] def half (I : Set ι) (i : ι) : Fin 2 := if i ∈ I then 0 else 1

/-- The reading of each hole uses only its own side. -/
@[expose] def halves (I : Set ι) (i : ι) : Set (Fin 2) := {half I i}

variable {I : Set ι}

omit [Fintype ι] in
theorem group_subset {i : ι} (hi : i ∈ I) : h i ⊆ group h I := subset_biUnion_of_mem hi

omit [Fintype ι] in
theorem group_union (h : ι → Set ℂ) (I : Set ι) : group h I ∪ group h Iᶜ = ⋃ i, h i := by
  ext w
  constructor
  · rintro (hw | hw) <;>
    · obtain ⟨i,_,hw⟩ := mem_iUnion₂.mp hw
      exact mem_iUnion.mpr ⟨i,hw⟩
  · intro hw
    obtain ⟨i,hw⟩ := mem_iUnion.mp hw
    by_cases hi : i ∈ I
    · exact Or.inl (group_subset hi hw)
    · exact Or.inr (group_subset (I := Iᶜ) hi hw)

omit [Fintype ι] in
private theorem opposite_subset {i : ι} : others ![group h I,group h Iᶜ] (half I i) ⊆ others h i := by
  intro w hw
  unfold half at hw
  by_cases hi : i ∈ I
  · rw [ite_eq_left hi,others_zero] at hw
    obtain ⟨k,hk,hw⟩ := mem_iUnion₂.mp hw
    exact others_subset (fun he => hk (by rw [he]; exact hi)) hw
  · rw [ite_eq_right hi,others_one] at hw
    obtain ⟨k,hk,hw⟩ := mem_iUnion₂.mp hw
    exact others_subset (fun he => hi (by rw [← he]; exact hk)) hw

/-- The codes of all holes are read from the two-hole chart of a splitting. -/
theorem Many.exists_split (m : Many Ω M D j h) (s : Sector Ω M D j)
    (P : Pairing Ω M D j (group h I) (group h Iᶜ)) :
    ∃ r : Records (m.K.chart m.E m.measurable) P.q (halves I),
      m.K.c =ᵐ[μ.toMeasure] r.base ∘ P.record.c ∧
      m.K.read =ᵐ[μ.toMeasure] r.map ∘ P.record.read := by
  refine Frame.exists_records s m.K P.record.codes _ P.q (halves I) ?_ fun i => ?_
  · rw [union_pair,group_union]
  · refine ⟨{half I i},Finset.singleton_nonempty _,by simp [halves],?_⟩
    simp only [Finset.mem_singleton,iUnion_iUnion_eq_left]
    exact compl_subset_compl.mpr (closure_mono opposite_subset)

/-- The two charts give the same physical operator to every coded event. -/
theorem Many.split_cuts [Nonempty ι] (m : Many Ω M D j h) (s : Sector Ω M D j)
    (hopen : ∀ i, IsOpen (h i)) (hne : ∀ i, (h i).Nonempty) (hI : I.Nonempty) (hIc : Iᶜ.Nonempty)
    (P : Pairing Ω M D j (group h I) (group h Iᶜ))
    (r : Records (m.K.chart m.E m.measurable) P.q (halves I))
    (hr : m.K.read =ᵐ[μ.toMeasure] r.map ∘ P.record.read) : r.Cuts m.e P.e := by
  refine r.cuts_of_sides m.e P.e fun i t ht => ?_
  let t' : Set (Code × Code) := (fun p => (r.base p.1,r.slot i p.1 (fun _ => p.2))) ⁻¹' t
  have ht' : MeasurableSet t' := ((r.measurable_base.comp measurable_fst).prodMk
    ((r.measurable_slot i).comp (measurable_fst.prodMk
      (measurable_pi_iff.mpr fun _ => measurable_snd)))) ht
  have he : (fun z => ((r.map z).1,(r.map z).2 i)) ⁻¹' t =
      (fun z : Code × (Fin 2 → Code) => (z.1,z.2 (half I i))) ⁻¹' t' := by
    ext z
    have hh : (fun k : halves I i => z.2 k.val) = fun _ => z.2 (half I i) := by
      funext k
      exact congrArg z.2 k.property
    change (r.base z.1,r.slot i z.1 (fun k => z.2 k.val)) ∈ t ↔ _
    rw [hh]
    rfl
  have hread := (m.restricts _ (measurable_slotEvent i ht)).marks s.vacuum
  have hpair := (P.restricts s _ ((((measurable_fst.prodMk ((measurable_pi_apply i).comp
    measurable_snd)).comp r.measurable_map)) ht)).marks s.vacuum
  have hevent : m.K.read ⁻¹' slotEvent i t =ᵐ[μ.toMeasure]
      P.record.read ⁻¹' ((fun z => ((r.map z).1,(r.map z).2 i)) ⁻¹' t) := by
    filter_upwards [hr] with φ hφ
    change ((m.K.read φ).1,(m.K.read φ).2 i) ∈ t ↔
      ((r.map (P.record.read φ)).1,(r.map (P.record.read φ)).2 i) ∈ t
    rw [hφ]
    rfl
  by_cases hi : i ∈ I
  · obtain ⟨k,hk⟩ := hIc
    refine s.unique (hopen k) (hne k) (m.remote (fun hik => hk (by rw [← hik]; exact hi)) t ht) ?_ hevent hread hpair
    have hz : half I i = 0 := ite_eq_left hi
    rw [hz] at he
    change P.op _ _ ∈ _
    rw [P.op_congr (hT' := (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)) ht') he]
    exact anti (s.ambient.generated.mono (group_subset hk)) (P.first t' ht')
  · obtain ⟨k,hk⟩ := hI
    refine s.unique (hopen k) (hne k) (m.remote (fun hik => hi (by rw [hik]; exact hk)) t ht) ?_ hevent hread hpair
    have hz : half I i = 1 := ite_eq_right hi
    rw [hz] at he
    change P.op _ _ ∈ _
    rw [P.op_congr (hT' := (measurable_fst.prodMk ((measurable_pi_apply 1).comp measurable_snd)) ht') he]
    exact anti (s.ambient.generated.mono (group_subset hk)) (P.second t' ht')

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
