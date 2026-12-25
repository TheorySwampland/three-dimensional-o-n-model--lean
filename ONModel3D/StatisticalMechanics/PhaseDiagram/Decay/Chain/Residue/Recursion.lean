module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Residue.Rule

/-! Output C2 in one plane: an ordinary label is the sum of its contractions with the labels at
the other points, decay-vanish.md, 四.11. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory Metric
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {ε r : ℝ} {p u : Space} {L n : ℕ} {c : Fin n → Space} {κ : Fin n → Kind}

/-- The contraction of an ordinary label of sign `s` with the content of the point `p`. -/
def Kind.contract (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (s : Bool) (p : Space)
    (W : List Piece) (R : ℕ) : Kind → ℝ
  | .double t => if s = !t then 2 * coefficient i j ν R * read i j ν (.spot t p :: W) R else 0
  | .residue s' t => if s = !t ∧ s' = !t then 2 * coefficient i j ν R * read i j ν W R else 0
  | .single t => if s = !t then read i j ν W R else 0

/-- The word without the content of the point `k`. -/
def others (L : ℕ) (ε : ℝ) (c : Fin n → Space) (κ : Fin n → Kind) (k : Fin n) : List Piece :=
  ((List.finRange n).erase k).flatMap fun l => (κ l).pieces L ε (c l)

theorem others_perm (L : ℕ) (ε : ℝ) (c : Fin n → Space) (κ : Fin n → Kind) (k : Fin n) :
    (word L ε c κ).Perm ((κ k).pieces L ε (c k) ++ others L ε c κ k) := by
  have h1 := (List.perm_cons_erase (List.mem_finRange k)).flatMap_right
    fun l => (κ l).pieces L ε (c l)
  rwa [List.flatMap_cons] at h1

theorem others_mem {k : Fin n} {a : Piece} (ha : a ∈ others L ε c κ k) :
    ∃ l, l ≠ k ∧ a ∈ (κ l).pieces L ε (c l) := by
  obtain ⟨l,hl,ha⟩ := List.mem_flatMap.mp ha
  exact ⟨l,((List.nodup_finRange n).mem_erase_iff.mp hl).1,ha⟩

theorem others_clear (hε : 0 < ε) (hd : ∀ k l, k ≠ l → 3 * ε < ‖c k - c l‖)
    (hL : ∀ k, ‖c k‖ + 2 * ε < L) (k : Fin n) : Clear (others L ε c κ k) := by
  refine ⟨fun a ha => ?_,List.pairwise_flatMap.mpr ⟨fun l _ => (Kind.clear hε (hL l) (κ l)).2,
    ((List.nodup_finRange n).erase k).imp fun {l m} hlm a ha b hb => ?_⟩⟩
  · obtain ⟨l,-,ha⟩ := others_mem ha
    exact (Kind.clear hε (hL l) (κ l)).1 a ha
  · exact (disjoint_ball (by linarith [hd l m hlm])).mono (Kind.inside hε L _ a ha)
      (Kind.inside hε L _ b hb)

/-- One term of the expansion. -/
theorem contract_limit (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    {ε' : ℝ} (hε : 0 < ε) (hε' : 4 * ε ≤ ε') (hr : 2 * ε' ≤ r) {W : List Piece} (hF : Free p r W)
    (hW : Clear W) (hL : ‖p‖ + r < L) (s : Bool) (κ : Kind) :
    Tendsto (fun R => read i j ν (.well s L ε' p :: (κ.pieces L ε p ++ W)) R -
      κ.contract i j ν s p W R) atTop (𝓝 0) := by
  have hc := hf.constant h hij
  cases κ with
  | double t =>
    by_cases hs : s = !t
    · subst hs
      have h1 := residue_rule h hij hf (by linarith : 0 < ε') hr hF hW (by linarith : ‖p‖ + 2 * ε' < L) (!t)
      simp only [Bool.not_not] at h1
      simp only [Kind.contract,ite_true]
      exact h1
    · have hst : s = t := by cases s <;> cases t <;> simp_all
      subst hst
      have h1 := hf.exclude h hij W p r ε' s L (by linarith) hr hF hW hL
      simp only [Kind.contract,hs,ite_false,sub_zero]
      exact h1
  | single t =>
    have h1 := hc.single W p r ε' s t L (by linarith) hr hF hW hL
    refine h1.congr fun R => ?_
    simp only [Kind.contract,ite_mul,one_mul,zero_mul]
    rfl
  | residue s' t =>
    have h1 := hc.double W p r ε ε' s' s t L hε hε' hr hF hW hL
    refine h1.congr fun R => ?_
    simp only [Kind.contract,ite_mul,zero_mul]
    congr 1
    · exact read_perm (.swap _ _ _)
    · simp only [and_comm]

/-- Output C2 in one plane. -/
theorem chain_rule (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν) (s : Bool)
    (hε : 0 < ε) (hr : 8 * ε ≤ r) (hc : ∀ k l, k ≠ l → Apart r (c k) (c l)) (hu : ∀ k, Apart r u (c k))
    (hua : ∃ a : Fin 3, ∀ k, 4 * r < |u a - c k a|)
    (hca : ∀ k, ∃ a : Fin 3, ∀ l, l ≠ k → 4 * r < |c k a - c l a|) (Lu : ‖u‖ + r < L)
    (Lc : ∀ k, ‖c k‖ + r < L) : Tendsto (fun R => read i j ν (.spot s u :: word L ε c κ) R -
      ∑ k, ‖u - c k‖⁻¹ * (κ k).contract i j ν s (c k) (others L ε c κ k) R) atTop (𝓝 0) := by
  have h1 := hf.expansion h hij n c κ s u r ε (4 * ε) L hε le_rfl (by linarith) hc hu hua Lu Lc
  have hd (k l : Fin n) (hkl : k ≠ l) : 3 * ε < ‖c k - c l‖ := by linarith [(hc k l hkl).dist]
  have hw (k : Fin n) : Clear (others L ε c κ k) := others_clear hε hd (fun k => by linarith [Lc k]) k
  have hF (k : Fin n) : Free (c k) r (others L ε c κ k) := by
    obtain ⟨a,ha⟩ := hca k
    let I := {l : Fin n // l ≠ k}
    let e := Fintype.equivFin I
    refine ⟨Fintype.card I,fun m => c (e.symm m).1,⟨fun m m' hm => hc _ _ fun e' => hm
      (e.symm.injective (Subtype.ext e')),fun b hb => ?_⟩,fun m => hc _ _ (e.symm m).2.symm,
        a,fun m => ha _ (e.symm m).2⟩
    obtain ⟨l,hl,hb⟩ := others_mem hb
    refine ⟨e ⟨l,hl⟩,?_⟩
    rw [Equiv.symm_apply_apply]
    exact (Kind.inside hε L _ b hb).trans (closedBall_subset_closedBall (by linarith))
  have h2 := tendsto_finsetSum Finset.univ fun k _ => (contract_limit h hij hf hε le_rfl
    (by linarith : 2 * (4 * ε) ≤ r) (hF k) (hw k) (Lc k) s (κ k)).const_mul ‖u - c k‖⁻¹
  simp only [mul_zero,Finset.sum_const_zero] at h2
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine h3.congr fun R => ?_
  have h4 (k : Fin n) : read i j ν (.well s L (4 * ε) (c k) :: word L ε c κ) R =
      read i j ν (.well s L (4 * ε) (c k) :: ((κ k).pieces L ε (c k) ++ others L ε c κ k)) R :=
    read_perm ((others_perm L ε c κ k).cons _)
  simp only [h4,mul_sub,Finset.sum_sub_distrib]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
