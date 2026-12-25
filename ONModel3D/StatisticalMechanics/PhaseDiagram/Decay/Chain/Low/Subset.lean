module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Low.Compare
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Window.Planar

/-! The planar contraction rule on subsets of a finite index set. A term indexed by `v`
removes `v` from the subset. This lets us retain just one positive pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n : ℕ} {p : Fin n → Space} {a : Fin 3}
  {c : Fin n → Bool} {s : Finset (Fin n)} {u : Fin n}

open Selector
open Duration (direction direction_unit planar_eq signedAtom)

/-- A word of ordinary planar labels on a subset of the positions. -/
def plain (c : Fin n → Bool) (p : Fin n → Space) (s : Finset (Fin n)) : List Piece :=
  s.toList.map fun k => .spot (c k) (p k)

theorem plain_mean (hij : i ≠ j) (R : ℕ) (c : Fin n → Bool) (p : Fin n → Space)
    (s : Finset (Fin n)) : Circle.word i j ν R (direction j ∘ c) (fun k => corner R (p k)) s ∅ =
      (√2) ^ s.card * read i j ν (plain c p s) R := by
  rw [planar_eq hij ν _ _ _ (Finset.empty_subset _),Finset.sdiff_empty,plain,read,List.map_map]
  congr 2

theorem plain_nonneg (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (R : ℕ) :
    0 ≤ read i j ν (plain c p s) R := by
  have h1 := Circle.word_nonneg h hij (f := direction j ∘ c)
    (fun k => (direction_unit hij _).le) (Growth.double_pos h hij R).le (fun k => corner R (p k)) s ∅
  rw [plain_mean hij] at h1
  exact nonneg_of_mul_nonneg_right h1 (by positivity)

theorem plain_all (c : Fin n → Bool) (p : Fin n → Space) (R : ℕ) :
    read i j ν (plain c p Finset.univ) R =
      read i j ν (List.ofFn fun k => .spot (c k) (p k)) R := by
  rw [plain,List.ofFn_eq_map]
  refine read_perm (List.Perm.map _ ?_)
  exact (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange _)).mpr fun k => by
    simp

theorem enumerate_perm {α : Type} [DecidableEq α] (s : Finset α) (e : Fin n ≃ ↥s) :
    ((List.finRange n).map fun k => (e k).val).Perm s.toList := by
  refine (List.perm_ext_iff_of_nodup
    ((List.nodup_finRange _).map (Subtype.val_injective.comp e.injective))
    (Finset.nodup_toList s)).mpr fun v => ?_
  rw [List.mem_map,Finset.mem_toList]
  constructor
  · rintro ⟨k,_,rfl⟩
    exact (e k).property
  · intro hv
    exact ⟨e.symm ⟨v,hv⟩,List.mem_finRange _,by simp⟩

theorem enumerate_erase_perm {α : Type} [DecidableEq α] (s : Finset α)
    (e : Fin n ≃ ↥s) (k : Fin n) :
    (((List.finRange n).erase k).map fun l => (e l).val).Perm (s.erase (e k).val).toList := by
  have h1 := (List.perm_cons_erase (List.mem_finRange k)).map (fun l => (e l).val)
  have h2 : s.toList.Perm ((e k).val :: (s.erase (e k).val).toList) := by
    simpa only [Finset.insert_erase (e k).property] using
      Finset.toList_insert (Finset.notMem_erase (e k).val s)
  exact List.Perm.cons_inv (h1.symm.trans ((enumerate_perm s e).trans h2))

theorem flat_singleton {α γ : Type} (l : List α) (f : α → γ) :
    l.flatMap (fun k => [f k]) = l.map f := by
  induction l <;> simp_all

/-- The planar contraction rule for an ordinary word. -/
theorem plain_rule (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (ha : ∀ k k', k ≠ k' → p k a ≠ p k' a) (hu : u ∉ s) (c : Fin n → Bool) :
    Tendsto (fun R => read i j ν (plain c p (insert u s)) R -
      ∑ v ∈ s, ‖p u - p v‖⁻¹ * (if c u = !c v then read i j ν (plain c p (s.erase v)) R else 0))
      atTop (𝓝 0) := by
  let e : Fin s.card ≃ ↥s := s.equivFin.symm
  let q (k) := p (e k).val
  let κ (k) := Kind.single (c (e k).val)
  obtain ⟨L,ε,_,h1⟩ := shadow_rule (e := a) h hij hf (c u) (p u) q κ
    (fun k l hkl => ha _ _ fun he => hkl (e.injective (Subtype.ext he)))
      fun k => ha _ _ fun he => hu (he ▸ (e k).property)
  refine h1.congr fun R => ?_
  congr 1
  · refine read_perm (List.Perm.trans ?_ ((Finset.toList_insert hu).map _).symm)
    refine List.Perm.cons _ ?_
    simp only [word,κ,Kind.pieces,flat_singleton]
    have h2 := (enumerate_perm s e).map fun k => Piece.spot (c k) (p k)
    rwa [List.map_map] at h2
  · rw [Finset.sum_subtype s (p := fun k => k ∈ s) (fun k => Iff.rfl)]
    refine Fintype.sum_equiv e _ _ fun k => ?_
    simp only [q,κ,Kind.contract]
    split_ifs
    · congr 1
      refine read_perm ?_
      simp only [others,Kind.pieces,flat_singleton]
      have h2 := (enumerate_erase_perm s e k).map fun l => Piece.spot (c l) (p l)
      rwa [List.map_map] at h2
    · rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
