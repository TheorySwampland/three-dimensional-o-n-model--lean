module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalZero
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Corridor

/-! When the ordinary supports are pairwise disjoint, the distinguished
point can meet at most one ordinary point. At zero translation the
corridor radius gives neighborhoods isolating this pair, or the
distinguished slot alone if there is no such point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick

open Critical (RealTest)

theorem eq_zero_of_singlePair {n : ℕ} (F : (Fin n → RealTest) →ₘₗ[ℝ] ℝ) (i : Fin n)
    (hsep : ∀ f : Fin n → RealTest, (∀ k, HasCompactSupport (⇑(f k))) →
      (∀ j, j ≠ i → Disjoint (tsupport (⇑(f i))) (tsupport (⇑(f j)))) → F f = 0)
    (hpair : ∀ j, j ≠ i → ∀ f : Fin n → RealTest, (∀ k, HasCompactSupport (⇑(f k))) →
      (∀ k, k ≠ i → k ≠ j → Disjoint (tsupport (⇑(f i))) (tsupport (⇑(f k))) ∧
        Disjoint (tsupport (⇑(f j))) (tsupport (⇑(f k)))) → F f = 0)
    (f : Fin n → RealTest) (hf : ∀ k, HasCompactSupport (⇑(f k)))
    (hd : ∀ j ∈ Finset.univ.erase i, ∀ k ∈ Finset.univ.erase i, j ≠ k →
      Disjoint (tsupport (⇑(f j))) (tsupport (⇑(f k)))) :
    F f = 0 := by
  apply eq_zero_of_localZero F f hf
  intro x hx
  have hj : ∃ j, ∀ k, k ≠ i → k ≠ j → x i ≠ x k ∧ x j ≠ x k := by
    by_cases hh : ∃ j, j ≠ i ∧ x i = x j
    · obtain ⟨j,hji,he⟩ := hh
      refine ⟨j,fun k hki hkj => ?_⟩
      have hd' := hd j (Finset.mem_erase.mpr ⟨hji,Finset.mem_univ _⟩)
        k (Finset.mem_erase.mpr ⟨hki,Finset.mem_univ _⟩) hkj.symm
      have hne : x j ≠ x k := fun h => Set.disjoint_left.mp hd' (hx j) (h.symm ▸ hx k)
      exact ⟨he ▸ hne,hne⟩
    · refine ⟨i,fun k hki _ => ?_⟩
      have hne : x i ≠ x k := fun h => hh ⟨k,hki,h⟩
      exact ⟨hne,hne⟩
  obtain ⟨j,hj⟩ := hj
  obtain ⟨δ,hδ,hnear⟩ := exists_corridor_radius x i j hj
  refine ⟨δ,hδ,fun g hg hdist => ?_⟩
  obtain ⟨w,_,hw⟩ := hnear g hdist
  have hzero : tsupport (⇑(g i)) ⊆ corridor i j g ∧ tsupport (⇑(g j)) ⊆ corridor i j g := by
    simpa only [zero_smul,SchwartzMap.compSubConstCLM_zero,ContinuousLinearMap.id_apply] using hw 0
  have hdis (k : Fin n) (hki : k ≠ i) (hkj : k ≠ j) :
      Disjoint (tsupport (⇑(g i))) (tsupport (⇑(g k))) ∧
        Disjoint (tsupport (⇑(g j))) (tsupport (⇑(g k))) :=
    ⟨Set.disjoint_left.mpr fun _ hy => hzero.1 hy k hki hkj,
      Set.disjoint_left.mpr fun _ hy => hzero.2 hy k hki hkj⟩
  rcases eq_or_ne j i with rfl | hji
  · exact hsep g hg fun k hk => (hdis k hk hk).1
  · exact hpair j hji g hg hdis

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick
end
