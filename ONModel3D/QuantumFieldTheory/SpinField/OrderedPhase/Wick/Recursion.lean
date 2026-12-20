module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Incidence
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.SinglePair
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.PairZero
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.CellSplit

/-! With one possible contact, the two tests can be transported to
infinity together after localizing the supports. Induction on the
ordinary overlaps gives the inserted identity for all compact tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Wick

open Critical (RealTest)

variable {N : ℕ+} {μ : FieldLaw N} {n : ℕ} {i j : Fin n}

theorem Realized.split_of_isolated_pair (h : Realized μ) (a : Fin n → SpinSpace N)
    (hij : i ≠ j) (f : Fin n → RealTest) (hf : ∀ k, HasCompactSupport (⇑(f k)))
    (hs : ∀ k, k ≠ i → k ≠ j → Disjoint (tsupport (⇑(f i))) (tsupport (⇑(f k))) ∧
      Disjoint (tsupport (⇑(f j))) (tsupport (⇑(f k)))) :
    h.data.insertion a i f = h.data.splitMoment {i,j} (readings a (laplaceTests i f)) := by
  let F := inserted (h.data.vectorMoment n - h.data.splitMoment {i,j}) a i
  have he (g : Fin n → RealTest) : F g = h.data.insertion a i g -
      h.data.splitMoment {i,j} (readings a (laplaceTests i g)) := by
    unfold F
    rw [h.data.insertion_apply,inserted_apply,sub_apply]
    rfl
  rw [← sub_eq_zero,← he]
  apply eq_zero_of_localZero F f hf
  intro x hx
  have hdist (k) (hki : k ≠ i) (hkj : k ≠ j) : x i ≠ x k ∧ x j ≠ x k := by
    obtain ⟨hi,hj⟩ := hs k hki hkj
    exact ⟨fun e => Set.disjoint_left.mp hi (hx i) (e.symm ▸ hx k),
      fun e => Set.disjoint_left.mp hj (hx j) (e.symm ▸ hx k)⟩
  obtain ⟨δ,hδ,H⟩ := exists_corridor_radius x i j hdist
  refine ⟨δ,hδ,fun g hg hnear => ?_⟩
  obtain ⟨w,hw,hwg⟩ := H g hnear
  rw [he,sub_eq_zero]
  exact h.split_of_line a hij g hg w hw hwg

theorem Realized.inserted_remainder_of_disjoint (h : Realized μ) (a : Fin n → SpinSpace N)
    (i : Fin n) (f : Fin n → RealTest) (hf : ∀ k, HasCompactSupport (⇑(f k)))
    (hd : ∀ j ∈ Finset.univ.erase i, ∀ k ∈ Finset.univ.erase i, j ≠ k →
      Disjoint (tsupport (⇑(f j))) (tsupport (⇑(f k)))) :
    inserted (h.data.remainder i) a i f = 0 := by
  refine eq_zero_of_singlePair _ i ?_ ?_ f hf hd
  · intro g hg hs
    rw [h.data.inserted_remainder,h.insertion_separated a i g hg hs,Finset.sum_eq_zero,sub_zero]
    intro j hj
    have hji := (Finset.mem_erase.mp hj).1
    exact h.splitMoment_zero a hji.symm g hg (hs j hji)
  · intro j hji g hg hs
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji,Finset.mem_univ _⟩
    rw [h.data.inserted_remainder,Finset.sum_eq_single_of_mem j hj,sub_eq_zero]
    · exact h.split_of_isolated_pair a hji.symm g hg hs
    · intro k hk hkj
      have hki := (Finset.mem_erase.mp hk).1
      exact h.splitMoment_zero a hki.symm g hg (hs k hki hkj).1

theorem Realized.cellBound_remainder (h : Realized μ) (i : Fin n) {j k : Fin n} (hjk : j ≠ k) :
    CellBound (h.data.remainder i) j k :=
  CellBound.sub_sum (Finset.univ.erase i) (fun l => h.data.splitMoment {i,l})
    (h.cellBound hjk) fun _ _ => h.cellBound_splitMoment hjk _

theorem Realized.inserted_remainder_zero (h : Realized μ) (a : Fin n → SpinSpace N)
    (i : Fin n) (f : Fin n → RealTest) (hf : ∀ k, HasCompactSupport (⇑(f k))) :
    inserted (h.data.remainder i) a i f = 0 := by
  refine eq_zero_of_overlap _ (Finset.univ.erase i) (fun _ => True)
    (fun _ _ _ _ => trivial) (fun g hg _ => h.inserted_remainder_of_disjoint a i g hg) ?_
    f hf trivial
  intro g _ _ j hj k hk hjk
  exact (h.cellBound_remainder i hjk).pairBound_inserted a (Finset.mem_erase.mp hj).1
    (Finset.mem_erase.mp hk).1 g

end Wick

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
