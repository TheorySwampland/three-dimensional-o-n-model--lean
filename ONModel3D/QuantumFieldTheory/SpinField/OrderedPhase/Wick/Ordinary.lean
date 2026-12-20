module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Overlap

/-! An insertion into one slot leaves the ordinary slots subject
to the same two-test estimate. This suffices to remove all overlaps
between ordinary slots when the distinguished test is separated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Wick

open Critical (RealTest)

open Function (update update_self update_of_ne update_comm)
variable {N : ℕ+} {n : ℕ} {μ : FieldLaw N} {i j k : Fin n}
  {F : (Fin n → SpinTest N) →ₘₗ[ℝ] ℝ}

theorem readings_update (a : Fin n → SpinSpace N) (f : Fin n → RealTest)
    (i : Fin n) (u : RealTest) :
    readings a (update f i u) = update (readings a f) i (directionTest (a i) u) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp only [readings,update_self]
  · simp only [readings,update_of_ne hj]

theorem laplaceTests_update_other (hji : j ≠ i) (f : Fin n → RealTest) (u : RealTest) :
    laplaceTests i (update f j u) = update (laplaceTests i f) j u := by
  rw [laplaceTests,update_of_ne hji.symm,update_comm hji]
  rfl

theorem laplaceTests_update_self (i : Fin n) (f : Fin n → RealTest) (u : RealTest) :
    laplaceTests i (update f i u) = update f i (negativeLaplace u) := by
  rw [laplaceTests,update_self,Function.update_idem]

theorem CellBound.direction (h : CellBound F i j) (a : Fin n → SpinSpace N)
    (f : Fin n → RealTest) :
    ∃ D : ℝ, 0 < D ∧ ∀ (x : Point 2) (r M L : ℝ),
      0 < r → 0 ≤ M → 0 ≤ L → ∀ u v : RealTest,
      (∀ y, ‖u y‖ ≤ M) → (∀ y, ‖v y‖ ≤ L) →
      (∀ y, r < ‖y-x‖ → u y = 0) → (∀ y, r < ‖y-x‖ → v y = 0) →
      |F (readings a (update (update f i u) j v))| ≤ D * r^5 * M * L := by
  obtain ⟨D,hD,H⟩ := h (readings a f)
  refine ⟨D * ‖a i‖ * ‖a j‖ + 1,by positivity,
    fun x r M L hr hM hL u v hu hv hsu hsv => ?_⟩
  rw [readings_update,readings_update]
  have hnorm (b : SpinSpace N) (g : RealTest) (C : ℝ) (hg : ∀ y, ‖g y‖ ≤ C) (y : Point 2) :
      ‖directionTest b g y‖ ≤ C * ‖b‖ := by
    rw [directionTest_apply,norm_smul]
    exact mul_le_mul_of_nonneg_right (hg y) (norm_nonneg _)
  refine (H x r (M * ‖a i‖) (L * ‖a j‖) hr (by positivity) (by positivity)
    _ _ (hnorm _ u M hu) (hnorm _ v L hv) (fun y hy => ?_) (fun y hy => ?_)).trans ?_
  · rw [directionTest_apply,hsu y hy,zero_smul]
  · rw [directionTest_apply,hsv y hy,zero_smul]
  rw [add_mul,add_mul,add_mul]
  exact le_add_of_le_of_nonneg (le_of_eq (by ring)) (by positivity)

theorem CellBound.pairBound_inserted (h : CellBound F j k) (a : Fin n → SpinSpace N)
    (hji : j ≠ i) (hki : k ≠ i) (f : Fin n → RealTest) :
    PairBound (inserted F a i) f j k := by
  obtain ⟨D,hD,H⟩ := h.direction a (laplaceTests i f)
  let M := SchwartzMap.seminorm ℝ 0 0 (f j)
  let L := SchwartzMap.seminorm ℝ 0 0 (f k)
  have hm : 0 ≤ M := apply_nonneg _ _
  have hl : 0 ≤ L := apply_nonneg _ _
  refine ⟨D * M * L + 1,by positivity,fun x r hr _ u v hu hv hsu hsv => ?_⟩
  rw [inserted_apply,laplaceTests_update_other hki,laplaceTests_update_other hji]
  refine (H x r M L hr hm hl u v (fun y => (hu y).trans (SchwartzMap.norm_le_seminorm ℝ _ _))
    (fun y => (hv y).trans (SchwartzMap.norm_le_seminorm ℝ _ _)) hsu hsv).trans ?_
  rw [add_mul]
  exact le_add_of_le_of_nonneg (le_of_eq (by ring)) (by positivity)

theorem Realized.insertion_separated (h : Realized μ) (a : Fin n → SpinSpace N)
    (i : Fin n) (f : Fin n → RealTest) (hf : ∀ j, HasCompactSupport (⇑(f j)))
    (hd : ∀ j, j ≠ i → Disjoint (tsupport (⇑(f i))) (tsupport (⇑(f j)))) :
    h.data.insertion a i f = 0 := by
  refine eq_zero_of_overlap _ (Finset.univ.erase i)
    (fun g => ∀ j, j ≠ i → Disjoint (tsupport (⇑(g i))) (tsupport (⇑(g j))))
    (fun _ _ hp hs j hj => (hp j hj).mono (hs i) (hs j)) ?_ ?_ f hf hd
  · intro g hg hi hs
    apply h.insertion_pairwise a i g hg
    intro j k hjk
    by_cases hj : j = i
    · subst j
      exact hi k hjk.symm
    by_cases hk : k = i
    · subst k
      exact (hi j hj).symm
    exact hs j (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)
      k (Finset.mem_erase.mpr ⟨hk,Finset.mem_univ _⟩) hjk
  · intro g _ _ j hj k hk hjk
    exact (h.cellBound hjk).pairBound_inserted a (Finset.mem_erase.mp hj).1
      (Finset.mem_erase.mp hk).1 g

end Wick

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
