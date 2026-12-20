module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropySplit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Window

/-! The cost of specifying a current on a subgraph. Summing out the
remaining arrows gives one Fourier coefficient of the exterior graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current

open MeasureTheory

variable {I B C E : Type} {A : E → ℝ}

/-- Both arrow directions of each selected bond. -/
def bothArrows (j : B ↪ E) : Arrow B ↪ Arrow E :=
  j.prodMap (Function.Embedding.refl Bool)

variable [Fintype I] [Fintype B] [Fintype E]

section Split

variable [Fintype C]

theorem law_split_atom (e : B ⊕ C ≃ E) (q : E → Charge I) (ha : ∀ i, 0 ≤ A i)
    (k : Arrow B → ℕ) :
    (law q ha).toMeasure.real {m | (splitCounts e m).1 = k} =
      weight (rate (A ∘ e ∘ Sum.inl)) k *
        coefficient (q ∘ e ∘ Sum.inr) (A ∘ e ∘ Sum.inr)
          (monomial (direction (q ∘ e ∘ Sum.inl)) k) / partition q A 1 := by
  let S := {m | (splitCounts e m).1 = k}
  let g := fun y => (splitCounts e).symm (k,y)
  have hi : Function.Injective g := fun _ _ he =>
    congrArg Prod.snd ((splitCounts e).symm.injective he)
  have hz (m) (hn : m ∉ Set.range g) :
      S.indicator (fun x => (law q ha).toMeasure.real {x}) m = 0 := by
    apply Set.indicator_of_notMem
    intro hm
    change (splitCounts e m).1 = k at hm
    apply hn
    refine ⟨(splitCounts e m).2,?_⟩
    simp only [g,← hm,Prod.mk.eta,Equiv.symm_apply_apply]
  have ho := hasSum_coefficient (q ∘ e ∘ Sum.inr) (A ∘ e ∘ Sum.inr)
    (monomial (direction (q ∘ e ∘ Sum.inl)) k)
  have hs := (ho.mul_left (weight (rate (A ∘ e ∘ Sum.inl)) k)).div_const (partition q A 1)
  rw [real_eq_tsum _ S]
  apply HasSum.tsum_eq
  apply (hi.hasSum_iff hz).mp
  apply hs.congr_fun
  intro y
  have hy : g y ∈ S := by
    change (splitCounts e ((splitCounts e).symm (k,y))).1 = k
    rw [Equiv.apply_symm_apply]
  rw [Function.comp_apply,Set.indicator_of_mem hy,law_mass,mass]
  unfold g
  rw [sector_split,one_mul]

theorem law_split_atom_le (e : B ⊕ C ≃ E) (q : E → Charge I) (ha : ∀ i, 0 ≤ A i)
    (k : Arrow B → ℕ) :
    (law q ha).toMeasure.real {m | (splitCounts e m).1 = k} ≤
      weight (rate (A ∘ e ∘ Sum.inl)) k / partition (q ∘ e ∘ Sum.inl) (A ∘ e ∘ Sum.inl) 1 := by
  have hc := fourier_le_one (q ∘ e ∘ Sum.inr) (A ∘ e ∘ Sum.inr)
    (monomial (direction (q ∘ e ∘ Sum.inl)) k)
  rw [fourier,div_le_iff₀ (partition_pos _ _ _),one_mul] at hc
  rw [law_split_atom,div_le_div_iff₀ (partition_pos _ _ _) (partition_pos _ _ _),
    mul_right_comm,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hc (partition_pos _ _ _).le).trans (partition_product_le e q ha))
    (weight_nonneg (rate_nonneg fun i => ha (e (.inl i))) k)

end Split

/-- The exterior can share arbitrary vertices with the selected bonds.
The denominator is the partition function with just the selected bonds. -/
theorem law_atom_le (j : B ↪ E) (q : E → Charge I) (ha : ∀ i, 0 ≤ A i) (k : Arrow B → ℕ) :
    (law q ha).toMeasure.real {m | m ∘ bothArrows j = k} ≤
      weight (rate (A ∘ j)) k / partition (q ∘ j) (A ∘ j) 1 := by
  classical
  let e : B ⊕ ↥((Set.range j)ᶜ : Set E) ≃ E :=
    ((Equiv.ofInjective j j.injective).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl _)
  exact law_split_atom_le e q ha k

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current
end
