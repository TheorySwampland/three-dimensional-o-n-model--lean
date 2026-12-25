module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Linear

/-! Words with contents at finitely many points, each with its own scale. The scales change
freely as long as the balls around the points meet nothing else, item 5 of the survey. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory Metric Set
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n L : ℕ} {s ε ε' : ℝ} {c : Fin n → Space} {κ : Fin n → Kind} {e e' : Fin n → ℝ}
  {k : Fin n} {l : List (Fin n)} {V : List Piece} {p : Space}

/-- The contents at the points `c k`, `k ∈ l`, with scales `e k`. -/
def content (L : ℕ) (e : Fin n → ℝ) (c : Fin n → Space) (κ : Fin n → Kind) (l : List (Fin n)) :
    List Piece := l.flatMap fun k => (κ k).pieces L (e k) (c k)

theorem content_word (L : ℕ) (ε : ℝ) (c : Fin n → Space) (κ : Fin n → Kind) :
    content L (fun _ => ε) c κ (List.finRange n) = word L ε c κ := rfl

/-- The balls of radius `s` around the points are disjoint, inside the box, and meet no
piece of the word `V`. -/
structure Room (L : ℕ) (s : ℝ) (c : Fin n → Space) (l : List (Fin n)) (V : List Piece) : Prop where
  clear : Clear V
  size : ∀ k ∈ l, ‖c k‖ + 2 * s < L
  pairwise : l.Pairwise fun k k' => Disjoint (closedBall (c k) s) (closedBall (c k') s)
  away : ∀ b ∈ V, ∀ k ∈ l, Disjoint b.region (closedBall (c k) s)

theorem Clear.append {V W : List Piece} (hV : Clear V) (hW : Clear W)
    (h : ∀ a ∈ V, ∀ b ∈ W, Disjoint a.region b.region) : Clear (V ++ W) :=
  ⟨fun a ha => (List.mem_append.mp ha).elim (hV.1 a) (hW.1 a),
    List.pairwise_append.mpr ⟨hV.2,hW.2,h⟩⟩

theorem Clear.perm {V W : List Piece} (h : Clear V) (hp : V.Perm W) : Clear W :=
  ⟨fun a ha => h.1 a (hp.mem_iff.mpr ha),h.2.perm hp fun h => h.symm⟩

theorem Room.cons (h : Room L s c (k :: l) V) (hε : 0 < ε) (hs : 3 / 2 * ε ≤ s) (κ : Kind) :
    Room L s c l (V ++ κ.pieces L ε (c k)) := by
  have hk : k ∈ k :: l := List.mem_cons_self
  have h1 : ∀ b ∈ κ.pieces L ε (c k), b.region ⊆ closedBall (c k) s := fun b hb =>
    (Kind.inside hε L κ b hb).trans (closedBall_subset_closedBall hs)
  have h2 := h.size k hk
  refine ⟨h.clear.append (Kind.clear hε (by linarith) κ) fun a ha b hb =>
    (h.away a ha k hk).mono_right (h1 b hb),fun m hm => h.size m (List.mem_cons_of_mem _ hm),
    (List.pairwise_cons.mp h.pairwise).2,fun b hb m hm => ?_⟩
  rcases List.mem_append.mp hb with hb | hb
  · exact h.away b hb m (List.mem_cons_of_mem _ hm)
  · exact ((List.pairwise_cons.mp h.pairwise).1 m hm).mono_left (h1 b hb)

theorem Room.clear_append (h : Room L s c l V) (he : ∀ k ∈ l, 0 < e k ∧ 3 / 2 * e k ≤ s) :
    Clear (V ++ content L e c κ l) := by
  induction l generalizing V with
  | nil => simpa [content] using h.clear
  | cons k l ih =>
    obtain ⟨h1,h2⟩ := he k List.mem_cons_self
    have h3 := ih (h.cons h1 h2 (κ k)) fun m hm => he m (List.mem_cons_of_mem _ hm)
    rwa [content,List.flatMap_cons,← List.append_assoc]

/-- The content of one point changes its scale. -/
theorem change_one (hn : Null i j ν) (h : Clear V) (hL : ‖p‖ + 2 * s < L)
    (hV : ∀ b ∈ V, Disjoint b.region (closedBall p s)) (hε : 0 < ε) (hs : 3 / 2 * ε ≤ s)
    (hε' : 0 < ε') (hs' : 3 / 2 * ε' ≤ s) (κ : Kind) :
    Tendsto (fun R => read i j ν (V ++ κ.pieces L ε p) R - read i j ν (V ++ κ.pieces L ε' p) R)
      atTop (𝓝 0) := by
  wlog hle : ε ≤ ε' generalizing ε ε'
  · have h1 := (this hε' hs' hε hs (le_of_not_ge hle)).neg
    simpa only [neg_sub,neg_zero] using h1
  cases κ with
  | double t => simp [Kind.pieces]
  | single t => simp [Kind.pieces]
  | residue s' t =>
    have h0 : ({p} : Set Space) ⊆ closedBall p s := singleton_subset_iff.mpr
      (mem_closedBall_self (by linarith))
    have h1 : Clear (V ++ [.pole t p]) := h.append
      ⟨by simp [Piece.Regular],List.pairwise_singleton _ _⟩ fun a ha b hb => by
        rw [List.mem_singleton.mp hb]
        exact (hV a ha).mono_right h0
    have hA : {x | ε ≤ ‖x - p‖ ∧ ‖x - p‖ ≤ 3 / 2 * ε'} ⊆ closedBall p s := fun x hx => by
      rw [mem_closedBall,dist_eq_norm]
      exact hx.2.trans hs'
    have h2 := well_change (s := s') hn h1 hε hle (by linarith) fun a ha => by
      rcases List.mem_append.mp ha with ha | ha
      · exact (hV a ha).symm.mono_left hA
      · rw [List.mem_singleton.mp ha]
        refine disjoint_left.mpr fun x hx hp => ?_
        have h3 := hx.1
        rw [show x = p from hp,sub_self,norm_zero] at h3
        linarith
    refine h2.congr fun R => ?_
    have h3 (δ : ℝ) : ((Piece.well s' L δ p) :: (V ++ [.pole t p])).Perm
        (V ++ (Kind.residue s' t).pieces L δ p) := List.perm_middle.symm
    rw [read_perm (h3 ε),read_perm (h3 ε')]

/-- All contents change their scales. -/
theorem Room.change (hn : Null i j ν) (h : Room L s c l V)
    (he : ∀ k ∈ l, 0 < e k ∧ 3 / 2 * e k ≤ s) (he' : ∀ k ∈ l, 0 < e' k ∧ 3 / 2 * e' k ≤ s) :
    Tendsto (fun R => read i j ν (V ++ content L e c κ l) R -
      read i j ν (V ++ content L e' c κ l) R) atTop (𝓝 0) := by
  induction l generalizing V with
  | nil => simp [content]
  | cons k l ih =>
    have hk : k ∈ k :: l := List.mem_cons_self
    obtain ⟨h1,h2⟩ := he k hk
    obtain ⟨h1',h2'⟩ := he' k hk
    have ht : ∀ m ∈ l, m ∈ k :: l := fun m hm => List.mem_cons_of_mem _ hm
    have h3 := ih (h.cons h1' h2' (κ k)) (fun m hm => he m (ht m hm)) fun m hm => he' m (ht m hm)
    have hr : Room L s c l V := ⟨h.clear,fun m hm => h.size m (ht m hm),
      (List.pairwise_cons.mp h.pairwise).2,fun b hb m hm => h.away b hb m (ht m hm)⟩
    have h4 : Clear (V ++ content L e c κ l) := hr.clear_append fun m hm => he m (ht m hm)
    have h5 : ∀ b ∈ V ++ content L e c κ l, Disjoint b.region (closedBall (c k) s) := by
      intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact h.away b hb k hk
      · obtain ⟨m,hm,hb⟩ := List.mem_flatMap.mp hb
        obtain ⟨h6,h7⟩ := he m (ht m hm)
        exact ((List.pairwise_cons.mp h.pairwise).1 m hm).symm.mono_left
          ((Kind.inside h6 L (κ m) b hb).trans (closedBall_subset_closedBall h7))
    have h6 := change_one hn h4 (h.size k hk) h5 h1 h2 h1' h2' (κ k)
    have h7 := h6.add h3
    rw [add_zero] at h7
    refine h7.congr fun R => ?_
    have h8 (P : List Piece) : (V ++ content L e c κ l ++ P).Perm (V ++ P ++ content L e c κ l) := by
      rw [List.append_assoc,List.append_assoc]
      exact List.perm_append_comm.append_left V
    have h9 (a : Fin n → ℝ) : V ++ content L a c κ (k :: l) =
        V ++ (κ k).pieces L (a k) (c k) ++ content L a c κ l := by
      rw [List.append_assoc,content,List.flatMap_cons]
      rfl
    rw [read_perm (h8 _),read_perm (h8 _),h9,h9]
    ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
