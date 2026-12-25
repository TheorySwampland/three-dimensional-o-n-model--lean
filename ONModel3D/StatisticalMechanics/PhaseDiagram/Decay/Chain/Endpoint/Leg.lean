module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Linear

/-! Two ordinary labels at sites in front of finitely many double labels with different
coordinates are taken one after the other by `Expansion`. The result is a finite sum of
words in which each of them is taken at a double label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory Metric Set
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {n : ℕ}
  {c : Fin n → Space} {t : Fin n → Bool} {a b p q : Space} {s s' : Bool} {r ε : ℝ} {L : ℕ}

/-- All coordinates of two points are far apart. -/
def Far (r : ℝ) (p q : Space) : Prop := ∀ a : Fin 3, 4 * r < |p a - q a|

theorem Far.symm (h : Far r p q) : Far r q p := fun a => by rw [abs_sub_comm]; exact h a

theorem Far.ne (hr : 0 < r) (h : Far r p q) : p ≠ q := by
  rintro rfl
  have := h 0
  rw [sub_self,abs_zero] at this
  linarith

theorem Far.apart (hr : 0 < r) (h : Far r p q) : Apart r p q := ⟨h.ne hr,fun a => .inr (h a)⟩

theorem Far.norm (h : Far r p q) : 4 * r < ‖p - q‖ := (h 0).trans_le (Tensor.abs_apply_le (p - q) 0)

/-- Double labels at the points `c`. -/
def poleWord (c : Fin n → Space) (t : Fin n → Bool) : List Piece :=
  (List.finRange n).map fun k => .pole (t k) (c k)

theorem word_double (L : ℕ) (ε : ℝ) (c : Fin n → Space) (t : Fin n → Bool) :
    word L ε c (fun k => .double (t k)) = poleWord c t := by
  simp only [word,poleWord,Kind.pieces]
  exact List.flatMap_pure_eq_map _ _

theorem word_cons (L : ℕ) (ε : ℝ) (p : Space) (c : Fin n → Space) (κ₀ : Kind) (κ : Fin n → Kind) :
    word L ε (Fin.cons p c : Fin (n + 1) → Space) (Fin.cons κ₀ κ : Fin (n + 1) → Kind) =
      κ₀.pieces L ε p ++ word L ε c κ := by
  simp [word,List.finRange_succ,List.flatMap_map]

/-- One double label receives an ordinary label. -/
theorem word_update (L : ℕ) (ε : ℝ) (c : Fin n → Space) (t : Fin n → Bool) (s : Bool) (k : Fin n) :
    (word L ε c (Function.update (fun k => .double (t k)) k (.residue s (t k)))).Perm
      (.well s L ε (c k) :: poleWord c t) := by
  have h := List.perm_cons_erase (List.mem_finRange k)
  have hd := List.nodup_finRange n
  have h1 : ((List.finRange n).erase k).flatMap (fun l =>
      ((Function.update (fun k => Kind.double (t k)) k (.residue s (t k))) l).pieces L ε (c l)) =
      ((List.finRange n).erase k).map fun l => Piece.pole (t l) (c l) := by
    rw [← List.flatMap_pure_eq_map]
    refine List.flatMap_congr fun l hl => ?_
    have hlk : l ≠ k := fun he => hd.not_mem_erase (he ▸ hl)
    simp [Function.update_of_ne hlk,Kind.pieces]
  refine (h.flatMap_right _).trans ?_
  rw [List.flatMap_cons,h1,Function.update_self]
  exact ((h.map fun l => Piece.pole (t l) (c l)).symm).cons _

theorem free_of (hr : 0 < r) (hc : ∀ k l, k ≠ l → Far r (c k) (c l)) (hp : ∀ k, Far r p (c k))
    {W : List Piece} (hW : ∀ a ∈ W, ∃ k, a.region ⊆ closedBall (c k) r) : Free p r W :=
  ⟨n,c,⟨fun k l hkl => (hc k l hkl).apart hr,hW⟩,fun k => (hp k).apart hr,0,fun k => hp k 0⟩

theorem poleWord_region (hr : 0 < r) : ∀ a ∈ poleWord c t, ∃ k, a.region ⊆ closedBall (c k) r := by
  intro a ha
  obtain ⟨k,-,rfl⟩ := List.mem_map.mp ha
  exact ⟨k,singleton_subset_iff.mpr (mem_closedBall_self hr.le)⟩

theorem poleWord_clear (hr : 0 < r) (hc : ∀ k l, k ≠ l → Far r (c k) (c l)) : Clear (poleWord c t) := by
  refine ⟨fun a ha => ?_,List.pairwise_map.mpr ((List.nodup_finRange n).imp fun {k l} hkl => ?_)⟩
  · obtain ⟨k,-,rfl⟩ := List.mem_map.mp ha
    trivial
  · exact disjoint_singleton.mpr ((hc k l hkl).ne hr)

/-- Two ordinary labels are contracted with each other or taken at the double labels. -/
theorem two_leg (he : Expansion i j ν) (hk : Constant i j ν) (hε : 0 < ε) (hr : 32 * ε ≤ r)
    (hc : ∀ k l, k ≠ l → Far r (c k) (c l)) (ha : ∀ k, Far r a (c k)) (hb : ∀ k, Far r b (c k))
    (hab : Far r a b) (La : ‖a‖ + r < L) (Lb : ‖b‖ + r < L) (Lc : ∀ k, ‖c k‖ + r < L) :
    Tendsto (fun R => read i j ν (.spot s a :: .spot s' b :: poleWord c t) R -
      (‖a - b‖⁻¹ * ((if s = !s' then 1 else 0) * read i j ν (poleWord c t) R) +
        ∑ k, ‖a - c k‖⁻¹ * ∑ l, ‖b - c l‖⁻¹ * read i j ν
          (.well s' L (16 * ε) (c l) :: .well s L (4 * ε) (c k) :: poleWord c t) R)) atTop (𝓝 0) := by
  have hr0 : 0 < r := by linarith
  have h1 := he (n + 1) (Fin.cons b c) (Fin.cons (.single s') fun k => .double (t k)) s a r ε (4 * ε)
    L hε le_rfl (by linarith) (fun k l => by
      refine Fin.cases ?_ (fun k => ?_) k <;> refine Fin.cases ?_ (fun l => ?_) l
      · exact fun h => absurd rfl h
      · exact fun _ => (hb l).apart hr0
      · exact fun _ => (hb k).symm.apart hr0
      · exact fun h => (hc k l fun e => h (by rw [e])).apart hr0)
    (fun k => by
      refine Fin.cases ?_ (fun k => ?_) k
      · exact hab.apart hr0
      · exact (ha k).apart hr0)
    ⟨0,fun k => by
      refine Fin.cases ?_ (fun k => ?_) k
      · exact hab 0
      · exact ha k 0⟩ La (fun k => by
      refine Fin.cases ?_ (fun k => ?_) k
      · exact Lb
      · exact Lc k)
  simp only [word_cons,word_double,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Kind.pieces,
    List.singleton_append] at h1
  have h2 := (hk.single (poleWord c t) b r (4 * ε) s s' L (by linarith) (by linarith)
    (free_of hr0 hc hb (poleWord_region hr0)) (poleWord_clear hr0 hc) Lb).const_mul ‖a - b‖⁻¹
  have h3 (k : Fin n) : Tendsto (fun R => read i j ν
      (.well s L (4 * ε) (c k) :: .spot s' b :: poleWord c t) R - ∑ l, ‖b - c l‖⁻¹ * read i j ν
        (.well s' L (16 * ε) (c l) :: .well s L (4 * ε) (c k) :: poleWord c t) R) atTop (𝓝 0) := by
    have h := he n c (Function.update (fun k => .double (t k)) k (.residue s (t k))) s' b r (4 * ε)
      (16 * ε) L (by linarith) (by linarith) (by linarith) (fun k l h => (hc k l h).apart hr0)
      (fun k => (hb k).apart hr0) ⟨0,fun k => hb k 0⟩ Lb Lc
    refine h.congr fun R => ?_
    rw [read_perm (((word_update L (4 * ε) c t s k).cons _).trans (List.Perm.swap _ _ _))]
    refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
    rw [read_perm ((word_update L (4 * ε) c t s k).cons _)]
  have h4 := (h1.add h2).add (tendsto_finsetSum Finset.univ fun k _ =>
    (h3 k).const_mul ‖a - c k‖⁻¹)
  simp only [mul_zero,add_zero,Finset.sum_const_zero] at h4
  refine h4.congr fun R => ?_
  simp only [mul_sub,Finset.sum_sub_distrib]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
