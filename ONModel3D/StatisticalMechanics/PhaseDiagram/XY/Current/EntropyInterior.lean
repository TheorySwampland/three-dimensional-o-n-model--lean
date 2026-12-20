module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyAtom
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.DivergenceWindow

/-! Internal bonds of a finite set and the complementary bonds of a
larger volume. Both colours have the same rate on the internal part. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current

variable {Λ Ω : Finset Site} {e : LatticeBond}

def internalBonds (Λ : Finset Site) : Finset LatticeBond :=
  (incidentBonds Λ).filter fun e => e.1 ∈ Λ ∧ target e ∈ Λ

theorem mem_internal : e ∈ internalBonds Λ ↔ e.1 ∈ Λ ∧ target e ∈ Λ :=
  ⟨fun h => (Finset.mem_filter.mp h).2,
    fun h => Finset.mem_filter.mpr ⟨mem_incident.mpr (.inl h.1),h⟩⟩

theorem internal_subset : internalBonds Λ ⊆ incidentBonds Λ :=
  Finset.filter_subset _ _

theorem internal_mono (h : Λ ⊆ Ω) : internalBonds Λ ⊆ internalBonds Ω := by
  intro e he
  obtain ⟨hx,hy⟩ := mem_internal.mp he
  exact mem_internal.mpr ⟨h hx,h hy⟩

def internalEmbedding (Λ : Finset Site) : ↥(internalBonds Λ) ↪ LatticeBond :=
  Function.Embedding.subtype _

def internalLift (h : Λ ⊆ Ω) : ↥(internalBonds Λ) ↪ ↥(incidentBonds Ω) :=
  Label.liftBond (internalEmbedding Λ) (fun i => incident_mono h (internal_subset i.property))

def outsideBonds (Λ Ω : Finset Site) : Finset LatticeBond :=
  incidentBonds Ω \ internalBonds Λ

def outsideLift (Λ Ω : Finset Site) : ↥(outsideBonds Λ Ω) ↪ ↥(incidentBonds Ω) :=
  Label.liftBond (Function.Embedding.subtype _) (fun i => (Finset.mem_sdiff.mp i.property).1)

def internalSplit (h : Λ ⊆ Ω) :
    ↥(internalBonds Λ) ⊕ ↥(outsideBonds Λ Ω) ≃ ↥(incidentBonds Ω) := by
  refine Equiv.ofBijective (Sum.elim (internalLift h) (outsideLift Λ Ω)) ⟨?_,?_⟩
  · refine Sum.elim_injective.mpr
      ⟨(internalLift h).injective,(outsideLift Λ Ω).injective,?_⟩
    intro a b he
    have hab : a.val = b.val := congrArg Subtype.val he
    exact (Finset.mem_sdiff.mp b.property).2 (hab ▸ a.property)
  · intro a
    by_cases ha : a.val ∈ internalBonds Λ
    · exact ⟨.inl ⟨a.val,ha⟩,rfl⟩
    · exact ⟨.inr ⟨a.val,Finset.mem_sdiff.mpr ⟨a.property,ha⟩⟩,rfl⟩

@[simp] theorem internalSplit_inl (h : Λ ⊆ Ω) (i : ↥(internalBonds Λ)) :
    internalSplit h (.inl i) = internalLift h i := rfl

@[simp] theorem internalSplit_inr (h : Λ ⊆ Ω) (i : ↥(outsideBonds Λ Ω)) :
    internalSplit h (.inr i) = outsideLift Λ Ω i := rfl

theorem splitCounts_internal (h : Λ ⊆ Ω) (m : Multiplicity Ω) :
    (splitCounts (internalSplit h) m).1 = m ∘ bothArrows (internalLift h) := rfl

theorem splitCounts_outside (h : Λ ⊆ Ω) (m : Multiplicity Ω) :
    (splitCounts (internalSplit h) m).2 = m ∘ bothArrows (outsideLift Λ Ω) := rfl

theorem extendCounts_internal (h : Λ ⊆ Ω) (m : Multiplicity Ω) :
    sample (bothArrows (internalEmbedding Λ)) (extendCounts Ω m) =
      m ∘ bothArrows (internalLift h) := by
  funext a
  have ha : a.1.val ∈ incidentBonds Ω := (internalLift h a.1).property
  change extendCounts Ω m (a.1.val,a.2) = _
  rw [extendCounts,dite_eq_left ha]
  rfl

theorem interaction_internal (c : Colour) (β : ℝ) (h : Λ ⊆ Ω) :
    interaction c β Ω ∘ internalLift h = fun _ => β := by
  funext i
  obtain ⟨hx,hy⟩ := mem_internal.mp i.property
  exact interaction_eq c β (internalLift h i) (h hx) (h hy)

theorem extendCharge_internal (h : Λ ⊆ Ω) (i : ↥(internalBonds Λ)) :
    extendCharge h (bondCharge Λ (internalLift (Finset.Subset.refl Λ) i)) =
      bondCharge Ω (internalLift h i) := by
  obtain ⟨hx,hy⟩ := mem_internal.mp i.property
  apply DFunLike.ext
  intro y
  change bondCharge Λ (internalLift (Finset.Subset.refl Λ) i)
    (fun x => y ⟨x.val,h x.property⟩) = _
  rw [bondCharge_apply (internalLift (Finset.Subset.refl Λ) i) hx hy,
    bondCharge_apply (internalLift h i) (h hx) (h hy)]
  rfl

/-- The partition function for freely fluctuating spins throughout `Λ`,
including the sites of its boundary layer. -/
def freePartition (β : ℝ) (Λ : Finset Site) : ℝ :=
  partition (bondCharge Λ) (freeCoupling β Λ Λ) 1

theorem freePartition_pos (β : ℝ) (Λ : Finset Site) : 0 < freePartition β Λ :=
  partition_pos _ _ _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current
end
