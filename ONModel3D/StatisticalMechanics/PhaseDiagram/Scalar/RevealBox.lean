module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Bad
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.RevealGraph

/-! Interior bonds of disjoint translated boxes and the event complementary
to the bad families in continuity/scalar-variance/finite.md, lines 73–88. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Reveal

def innerEdges (E : Finset LatticeBond) (r : ℕ) (c : Site) : Finset ↥E :=
  Finset.univ.filter fun e : ↥E =>
    e.val.1 ∈ move c (box r) ∧ target e.val ∈ move c (box r)

variable {E : Finset LatticeBond} {r k : ℕ} {c : Site}
    {C : Finset Site} {A : Finset (Finset Site)}

theorem mem_innerEdges {e : ↥E} : e ∈ innerEdges E r c ↔
    e.val.1 ∈ move c (box r) ∧ target e.val ∈ move c (box r) := by
  simp only [innerEdges, Finset.mem_filter, Finset.mem_univ, true_and]

theorem innerEdges_card (E : Finset LatticeBond) (r : ℕ) (c : Site) :
    (innerEdges E r c).card ≤ 3*(2*r+1)^3 := by
  let S := move c (box r) ×ˢ (Finset.univ : Finset (Fin 3))
  have hi : Set.MapsTo (Subtype.val : ↥E → LatticeBond) (innerEdges E r c) S :=
    fun _ he => Finset.mem_product.mpr ⟨(mem_innerEdges.mp he).1, Finset.mem_univ _⟩
  refine (Finset.card_le_card_of_injOn _ hi Subtype.val_injective.injOn).trans_eq ?_
  rw [Finset.card_product, move, Finset.card_map, Pressure.box_card,
    Finset.card_univ, Fintype.card_fin, Nat.mul_comm]

theorem innerEdges_disjoint (E : Finset LatticeBond) (h : Separated r C) :
    (C : Set Site).PairwiseDisjoint (innerEdges E r) := by
  intro c hc d hd hcd
  exact Finset.disjoint_left.mpr fun _ he hf =>
    Finset.disjoint_left.mp (h hc hd hcd) (mem_innerEdges.mp he).1 (mem_innerEdges.mp hf).1

/-- Any edge lost under a change of configuration must be accounted for
by a Bernoulli coordinate changed from open to closed. -/
def Changes (G : (↥E → Bool) → SimpleGraph Site) : Prop :=
  ∀ ω τ, ∀ ⦃u v⦄, (G ω).Adj u v → (G τ).Adj u v ∨
    ∃ e : ↥E, ω e = true ∧ τ e = false ∧ (u = e.val.1 ∨ u = target e.val)

variable {G : (↥E → Bool) → SimpleGraph Site}

theorem Changes.mono (h : Changes G) : Monotone G := by
  intro ω τ hw u v huv
  rcases h ω τ huv with ht | ⟨e,he,he',_⟩
  · exact ht
  · have hle := hw e
    rw [he, he'] at hle
    exact ((by decide : ¬(true : Bool) ≤ false) hle).elim

theorem Changes.drop (h : Changes G) (r : ℕ) (D : Finset Site) (ω : ↥E → Bool)
    ⦃u v : Site⦄ (huv : (G ω).Adj u v) :
    (G (mask (innerEdges E r) D ω)).Adj u v ∨ ∃ c ∈ D, u ∈ move c (box r) := by
  rcases h ω (mask (innerEdges E r) D ω) huv with ht | ⟨e,he,he',hu⟩
  · exact .inl ht
  have hin : e ∈ D.biUnion (innerEdges E r) := by
    by_contra hn
    rw [mask, ite_eq_right hn, he] at he'
    contradiction
  obtain ⟨c,hc,hmem⟩ := Finset.mem_biUnion.mp hin
  obtain ⟨h₁,h₂⟩ := mem_innerEdges.mp hmem
  exact .inr ⟨c,hc,hu.elim (fun e => e.symm ▸ h₁) (fun e => e.symm ▸ h₂)⟩

theorem touches_of_not_bad {Ω : Type*} {K : Ω → Set Site} {ω : Ω}
    (hC : C ∈ A) (hsize : C.card = k) (h : ω ∉ bad r k A K) :
    ∀ D ⊆ C, C.card ≤ 2*D.card → ∃ c ∈ D, ∃ u ∈ move c (box r), u ∈ K ω := by
  intro D hs hm
  by_contra hn
  refine h ⟨C, hC, D, hs, hsize ▸ hm, Set.disjoint_left.mpr ?_⟩
  intro u hu hmem
  obtain ⟨c, hc, hm'⟩ := Finset.mem_biUnion.mp hmem
  exact hn ⟨c, hc, u, hm', hu⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Reveal
end
