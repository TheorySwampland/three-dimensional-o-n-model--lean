module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Partition.Rim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Thin.Trim

/-! Two increments over a variable open base. Enlarge that base just at
the second interface. This yields an open test disjoint from the first
increment and recovers the second reading by circular removals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Partition

open Metric Set
open UniqueCFT.Entropy.Sweep (CircleCover PlanarLocal)
open UniqueCFT.Entropy.PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H}
    {K W O D E F G I J A B : Set ℂ}

open Thin (Changes)
open Loop.Time
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)

/-- E is the common base, F and G are the separate enlargements.
A contains the closure of E. -/
structure ChangesPair (D I J E F G A : Set ℂ) : Prop where
  base : IsOpen E
  left : IsOpen F
  right : IsOpen G
  bounded : Bornology.IsBounded G
  enlarge : IsOpen A
  band : IsOpen J
  inner : closure E ⊆ A
  mono : E ⊆ F
  meet : F ∩ G ⊆ E
  fixed : D \ E ⊆ I ∪ J
  extra : F \ D ⊆ I ∪ J
  first : F \ E ⊆ I
  second : closure (G \ E) ⊆ J

private theorem join_right (h : ChangesPair D I J E F G A) (hm : Monotone M)
    (hc : closure (G \ E) ∩ closure E ⊆ O) (hr : RemovableRim M O) :
    M G ≤ M ((E ∪ O) ∪ (G \ closure (E ∪ O))) := by
  refine (hr G h.right h.bounded).trans (hm ?_)
  rintro z (hz | ⟨hz,ho⟩)
  · exact Or.inl (Or.inr hz)
  by_cases he : z ∈ E
  · exact Or.inl (Or.inl he)
  refine Or.inr ⟨hz,?_⟩
  rw [closure_union]
  rintro (hh|hh)
  · exact ho (subset_closure (hc ⟨subset_closure ⟨hz,he⟩,hh⟩))
  · exact ho hh

theorem partition_changes {N : Ground H} {t : ℕ → ℝ} {V : Filter Light.Index}
    (q : Lower.Source N t V) (h : ChangesPair D I J E F G A) :
    ∃ P Q Z, Changes D I J P Q Z ∧ E ⊆ P ∧ P ⊆ A ∧ F ⊆ Q ∧ Q ⊆ F ∪ A ∧ Z ⊆ G ∧
      planeNet N.net G ≤ join (planeNet N.net P) (planeNet N.net Z) := by
  have hk : IsCompact (closure (G \ E) ∩ closure E) :=
    (h.bounded.subset sdiff_subset).isCompact_closure.inter_right isClosed_closure
  obtain ⟨O,ho,hk',hs,hr⟩ := rim_cover q.planar.isotone q.circles hk (h.enlarge.inter h.band)
    fun _ hz => ⟨h.inner hz.2,h.second hz.1⟩
  have hP := h.base.union ho
  have hQ := h.left.union ho
  have hZ := h.right.sdiff (isClosed_closure (s := E ∪ O))
  have ha : O ⊆ A := hs.trans inter_subset_left
  refine ⟨E ∪ O,F ∪ O,G \ closure (E ∪ O),?_,subset_union_left,
    union_subset (subset_closure.trans h.inner) ha,subset_union_left,union_subset_union (Subset.refl _) ha,
    sdiff_subset,?_⟩
  · refine ⟨hP,hQ,hZ,union_subset_union h.mono (Subset.refl _),disjoint_left.mpr ?_,?_,?_,?_,?_⟩
    · rintro z (hz|hz) ⟨hy,hn⟩
      · exact hn (subset_closure (Or.inl (h.meet ⟨hz,hy⟩)))
      · exact hn (subset_closure (Or.inr hz))
    · exact fun _ hz => h.fixed ⟨hz.1,fun he => hz.2 (Or.inl he)⟩
    · rintro z ⟨hz|hz,hd⟩
      · exact h.extra ⟨hz,hd⟩
      · exact Or.inr (hs hz).2
    · rintro z ⟨hz|hz,hp⟩
      · exact h.first ⟨hz,fun he => hp (Or.inl he)⟩
      · exact (hp (Or.inr hz)).elim
    · exact fun _ hz => h.second (subset_closure ⟨hz.1,fun he =>
        hz.2 (subset_closure (Or.inl he))⟩)
  · rw [← Thin.window_join q hP hZ]
    exact join_right h q.planar.isotone hk' hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Partition
