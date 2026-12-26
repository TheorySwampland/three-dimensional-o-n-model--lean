module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Support

/-! Measurability and attainment of the extremal readings of each compact fibre. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport

open MeasureTheory Set

variable {ι : Type*} [Fintype ι]
  {S : Set ((ι → ℝ) × (ι → ℝ))} {f : ((ι → ℝ) × (ι → ℝ)) → ι → ℝ}
  {g : ((ι → ℝ) × (ι → ℝ)) → ℝ} {x : ι → ℝ}
  {π : Measure ((ι → ℝ) × (ι → ℝ))}
local notation "P" => ((ι → ℝ) × (ι → ℝ))

omit [Fintype ι] in
theorem fibreMax_mem (hS : IsCompact S) (hf : Continuous f) (hg : Continuous g)
    (hx : x ∈ f '' S) : ∃ z ∈ S, f z = x ∧ g z = fibreMax S f g x := by
  have hn : (S ∩ f ⁻¹' {x}).Nonempty := by
    obtain ⟨z, hz, he⟩ := hx
    exact ⟨z, hz, he⟩
  obtain ⟨w, ⟨hw, e⟩, h⟩ :=
    ((hS.inter_right (isClosed_singleton.preimage hf)).image hg).sSup_mem (hn.image g)
  exact ⟨w, hw, e, h⟩

omit [Fintype ι] in
theorem le_fibreMax (hS : IsCompact S) (hf : Continuous f) (hg : Continuous g) {z : P}
    (hz : z ∈ S) : g z ≤ fibreMax S f g (f z) :=
  le_csSup ((hS.inter_right (isClosed_singleton.preimage hf)).image hg).bddAbove
    ⟨z, ⟨hz, rfl⟩, rfl⟩

theorem measurable_fibreMax (hS : IsCompact S) (hf : Continuous f) (hg : Continuous g) :
    Measurable (fibreMax S f g) := by
  apply measurable_of_Ici
  intro t
  have e : fibreMax S f g ⁻¹' Ici t =
      f '' (S ∩ g ⁻¹' Ici t) ∪ ((f '' S)ᶜ ∩ (fun _ => (0 : ℝ)) ⁻¹' Ici t) := by
    ext x
    by_cases hx : x ∈ f '' S
    · obtain ⟨z, hz, he, hm⟩ := fibreMax_mem hS hf hg hx
      constructor
      · intro ht
        exact Or.inl ⟨z, ⟨hz, show t ≤ g z from hm.symm ▸ (show t ≤ fibreMax S f g x from ht)⟩, he⟩
      · rintro (⟨z, ⟨hz, ht⟩, rfl⟩|h)
        · exact (show t ≤ g z from ht).trans (le_fibreMax hS hf hg hz)
        · exact (h.1 hx).elim
    · have he : S ∩ f ⁻¹' {x} = ∅ := eq_empty_iff_forall_notMem.mpr
        fun z hz => hx ⟨z, hz.1, hz.2⟩
      have ho : x ∉ f '' (S ∩ g ⁻¹' Ici t) := fun h => hx (image_mono inter_subset_left h)
      simp [fibreMax, he, ho, hx, Real.sSup_empty]
  rw [e]
  exact ((hS.inter_right (isClosed_Ici.preimage hg)).image hf).measurableSet.union
    ((hS.image hf).measurableSet.compl.inter (measurable_const measurableSet_Ici))

theorem measurable_target (hπ : IsCompact π.support) : Measurable (target π) :=
  measurable_pi_iff.mpr fun i =>
    measurable_fibreMax hπ continuous_fst ((continuous_apply i).comp continuous_snd)

theorem measurable_source (hπ : IsCompact π.support) : Measurable (source π) :=
  measurable_pi_iff.mpr fun i =>
    measurable_fibreMax hπ continuous_snd ((continuous_apply i).comp continuous_fst)

omit [Fintype ι] in
theorem target_mem (hπ : IsCompact π.support) (hx : x ∈ Prod.fst '' π.support) (i : ι) :
    ∃ y, (x, y) ∈ π.support ∧ y i = target π x i := by
  obtain ⟨⟨u, y⟩, hz, e, h⟩ := fibreMax_mem hπ continuous_fst
    ((continuous_apply i).comp continuous_snd) hx
  change u = x at e
  subst u
  exact ⟨y, hz, h⟩

omit [Fintype ι] in
theorem source_mem (hπ : IsCompact π.support) (hx : x ∈ Prod.snd '' π.support) (i : ι) :
    ∃ y, (y, x) ∈ π.support ∧ y i = source π x i := by
  obtain ⟨⟨y, u⟩, hz, e, h⟩ := fibreMax_mem hπ continuous_snd
    ((continuous_apply i).comp continuous_fst) hx
  change u = x at e
  subst u
  exact ⟨y, hz, h⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport
