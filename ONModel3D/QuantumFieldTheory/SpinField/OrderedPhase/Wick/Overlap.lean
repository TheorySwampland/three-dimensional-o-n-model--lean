module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.OverlapPair

/-! Induction on the set of intersecting pairs of ordinary slots.
Shrinking both supports can only delete pairs, and the separated term
deletes the chosen pair. The other slots need no separation assumption. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick

open Critical (RealTest)

variable {n : ℕ}

private def overlapPairs (s : Finset (Fin n)) (f : Fin n → RealTest) : Finset (Fin n × Fin n) := by
  classical
  exact (s ×ˢ s).filter fun p =>
    p.1 ≠ p.2 ∧ ¬ Disjoint (tsupport (⇑(f p.1))) (tsupport (⇑(f p.2)))

private theorem mem_overlapPairs {s : Finset (Fin n)} {f : Fin n → RealTest} {i j : Fin n} :
    (i,j) ∈ overlapPairs s f ↔ i ∈ s ∧ j ∈ s ∧ i ≠ j ∧
      ¬ Disjoint (tsupport (⇑(f i))) (tsupport (⇑(f j))) := by
  classical
  simp only [overlapPairs,Finset.mem_filter,Finset.mem_product,and_assoc]

private theorem overlapPairs_mono (s : Finset (Fin n)) {f g : Fin n → RealTest}
    (h : ∀ i, tsupport (⇑(g i)) ⊆ tsupport (⇑(f i))) :
    overlapPairs s g ⊆ overlapPairs s f := by
  rintro ⟨i,j⟩ hp
  obtain ⟨hi,hj,hij,hn⟩ := mem_overlapPairs.mp hp
  exact mem_overlapPairs.mpr ⟨hi,hj,hij,fun hd => hn (hd.mono (h i) (h j))⟩

theorem eq_zero_of_overlap (F : (Fin n → RealTest) →ₘₗ[ℝ] ℝ)
    (s : Finset (Fin n)) (P : (Fin n → RealTest) → Prop)
    (hP : ∀ f g : Fin n → RealTest, P f → (∀ i, tsupport (⇑(g i)) ⊆ tsupport (⇑(f i))) → P g)
    (hzero : ∀ f : Fin n → RealTest, (∀ i, HasCompactSupport (⇑(f i))) → P f →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (tsupport (⇑(f i))) (tsupport (⇑(f j)))) → F f = 0)
    (hb : ∀ f : Fin n → RealTest, (∀ i, HasCompactSupport (⇑(f i))) → P f →
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → PairBound F f i j)
    (f : Fin n → RealTest) (hf : ∀ i, HasCompactSupport (⇑(f i))) (hp : P f) :
    F f = 0 := by
  classical
  induction hs : overlapPairs s f using Finset.strongInductionOn generalizing f with | _ t ih
  subst t
  by_cases hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (tsupport (⇑(f i))) (tsupport (⇑(f j)))
  · exact hzero f hf hp hd
  push Not at hd
  obtain ⟨i,hi,j,hj,hij,hn⟩ := hd
  apply eq_zero_of_pairBound hij (hf i) (hb f hf hp i hi j hj hij)
  intro u v hu hv huv
  let g := Function.update (Function.update f i u) j v
  have hgi : g i = u := by simp [g,hij]
  have hgj : g j = v := by simp [g]
  have hsub (k : Fin n) : tsupport (⇑(g k)) ⊆ tsupport (⇑(f k)) := by
    by_cases hki : k = i
    · rwa [hki,hgi]
    by_cases hkj : k = j
    · rwa [hkj,hgj]
    simp [g,hki,hkj]
  have hlt : overlapPairs s g ⊂ overlapPairs s f := by
    refine (Finset.ssubset_iff_of_subset (overlapPairs_mono s hsub)).mpr
      ⟨(i,j),mem_overlapPairs.mpr ⟨hi,hj,hij,hn⟩,?_⟩
    intro hmem
    apply (mem_overlapPairs.mp hmem).2.2.2
    rwa [hgi,hgj]
  have hg (k : Fin n) : HasCompactSupport (⇑(g k)) :=
    (hf k).isCompact.of_isClosed_subset (isClosed_tsupport _) (hsub k)
  exact ih _ hlt g hg (hP f g hp hsub) rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick
end
