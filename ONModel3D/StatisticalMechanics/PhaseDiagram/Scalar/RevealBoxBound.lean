module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.RevealBox
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.GraphBox

/-! Bound (7) of continuity/scalar-variance/finite.md, lines 73–88, for
a chosen family of translated lattice boxes in a finite edge set. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Reveal

variable {E : Finset LatticeBond} {r k : ℕ} {C : Finset Site} {A : Finset (Finset Site)}
    {G : (↥E → Bool) → SimpleGraph Site} {p : ℝ}

theorem innerEdges_covered {Λ : Finset Site} (hΛ : cells r C ⊆ Λ) :
    ∀ c ∈ C, ∀ u ∈ move c (box r), ∀ d : Fin 3,
      u + Pi.single d 1 ∈ move c (box r) → (u,d) ∈ incidentBonds Λ :=
  fun _ hc _ hu _ _ => mem_incident.mpr (.inl (hΛ (cell_subset hc hu)))

theorem linked_innerEdges
    (hopen : ∀ ω e, ω e = true → (G ω).Adj e.val.1 (target e.val))
    (hE : ∀ c ∈ C, ∀ u ∈ move c (box r), ∀ d : Fin 3,
      u + Pi.single d 1 ∈ move c (box r) → (u,d) ∈ E) :
    ∀ c ∈ C, ∀ ω ∈ opened (innerEdges E r c), ∀ u ∈ move c (box r),
      ∀ v ∈ move c (box r), (G ω).Reachable u v := by
  intro c hc ω ho
  apply move_box_connected (G ω) r c
  intro u hu d hv
  let e : ↥E := ⟨(u,d), hE c hc u hu d hv⟩
  exact hopen ω e (ho e (mem_innerEdges.mpr ⟨hu,hv⟩))

theorem box_le (hp : p ∈ Set.Icc (0:ℝ) 1) (hC : C ∈ A) (hsize : C.card = k)
    (hsep : Separated r C) (G : (↥E → Bool) → SimpleGraph Site) (B : Set Site) (x : Site)
    (hchange : Changes G)
    (hopen : ∀ ω e, ω e = true → (G ω).Adj e.val.1 (target e.val))
    (hE : ∀ c ∈ C, ∀ u ∈ move c (box r), ∀ d : Fin 3,
      u + Pi.single d 1 ∈ move c (box r) → (u,d) ∈ E)
    {P : Set Site} (hpath : ∀ ω, ∀ y ∈ P, (G ω).Reachable y x)
    (hvisit : ∀ c ∈ C, ∃ y ∈ P, y ∈ move c (box r)) :
    prob p {ω | x ∉ cluster (G ω) B ∧ ω ∉ bad r k A (fun τ => cluster (G τ) B)} ≤
      (1-p^(3*(2*r+1)^3))^((k+1)/2) := by
  have hc := connect_of_path (T := innerEdges E r)
    (U := fun c => (move c (box r) : Set Site)) hpath hvisit
    (linked_innerEdges hopen hE)
  have h := graph_le hp (innerEdges_disjoint E hsep) (fun c _ => innerEdges_card E r c)
    G B (fun c => (move c (box r) : Set Site)) x hchange.mono
    (fun D _ ω => hchange.drop r D ω) hc
  rw [hsize] at h
  refine (prob_mono hp ?_).trans h
  intro ω hω
  exact ⟨hω.1, by simpa only [hsize, Finset.mem_coe] using touches_of_not_bad hC hsize hω.2⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Reveal
end
