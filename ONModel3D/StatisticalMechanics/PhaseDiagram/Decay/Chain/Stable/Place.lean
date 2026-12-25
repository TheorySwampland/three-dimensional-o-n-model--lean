module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Linear

/-! Words given by a list of points with their contents, item 8 of decay-vanish.md, section four:
the expansion of one ordinary label, the contraction at one of the points and the change of the
scale of all windows, each as the radius tends to infinity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory Metric
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {L : ℕ}
  {r ε ε₀ : ℝ} {V : List (Space × Kind)} {p u : Space} {κ : Kind} {s : Bool}

/-- The pieces of the contents at a list of points. -/
def spell (L : ℕ) (ε : ℝ) (V : List (Space × Kind)) : List Piece :=
  V.flatMap fun v => v.2.pieces L ε v.1

/-- The points are pairwise apart and lie in the box. -/
structure Placed (L : ℕ) (r : ℝ) (V : List (Space × Kind)) : Prop where
  apart : V.Pairwise fun v w => Apart r v.1 w.1
  inside : ∀ v ∈ V, ‖v.1‖ + r < L

theorem Apart.symm {p q : Space} (h : Apart r p q) : Apart r q p :=
  ⟨h.1.symm,fun a => (h.2 a).imp Eq.symm fun h1 => by rwa [abs_sub_comm]⟩

theorem spell_cons (v : Space × Kind) (V : List (Space × Kind)) :
    spell L ε (v :: V) = v.2.pieces L ε v.1 ++ spell L ε V := List.flatMap_cons

theorem spell_eq_word (L : ℕ) (ε : ℝ) (V : List (Space × Kind)) :
    spell L ε V = word L ε (fun k : Fin V.length => (V.get k).1) fun k => (V.get k).2 := by
  rw [word,spell]
  conv_lhs => rw [← List.map_get_finRange V]
  rw [List.flatMap_map]

theorem Placed.tail {v : Space × Kind} (h : Placed L r (v :: V)) : Placed L r V :=
  ⟨(List.pairwise_cons.mp h.apart).2,fun w hw => h.inside w (List.mem_cons_of_mem _ hw)⟩

theorem spell_inside (hε : 0 < ε) (h : 2 * ε ≤ r) {b : Piece} (hb : b ∈ spell L ε V) :
    ∃ v ∈ V, b.region ⊆ closedBall v.1 r := by
  obtain ⟨v,hv,h1⟩ := List.mem_flatMap.mp hb
  exact ⟨v,hv,(Kind.inside hε L v.2 b h1).trans (closedBall_subset_closedBall (by linarith))⟩

theorem ball_disjoint {q : Space} (h : Apart r p q) :
    Disjoint (closedBall p r) (closedBall q r) := by
  rcases le_or_gt r 0 with hr | hr
  · refine Set.disjoint_left.mpr fun x h1 h2 => h.1 ?_
    rw [mem_closedBall] at h1 h2
    exact (dist_le_zero.mp (h1.trans hr)).symm.trans (dist_le_zero.mp (h2.trans hr))
  · refine closedBall_disjoint_closedBall ?_
    rw [dist_eq_norm]
    linarith [h.dist]

theorem Placed.clear (hε : 0 < ε) (h : 2 * ε ≤ r) (hV : Placed L r V) : Clear (spell L ε V) := by
  have h1 (v : Space × Kind) (hv : v ∈ V) := Kind.clear hε (L := L) (p := v.1)
    (by linarith [hV.inside v hv]) v.2
  refine ⟨fun b hb => ?_,List.pairwise_flatMap.mpr ⟨fun v hv => (h1 v hv).2,
    hV.apart.imp fun {v w} hvw b hb c hc => ?_⟩⟩
  · obtain ⟨v,hv,h2⟩ := List.mem_flatMap.mp hb
    exact (h1 v hv).1 b h2
  · have h3 (v : Space × Kind) {b : Piece} (hb : b ∈ v.2.pieces L ε v.1) :
        b.region ⊆ closedBall v.1 r :=
      (Kind.inside hε L v.2 b hb).trans (closedBall_subset_closedBall (by linarith))
    exact (ball_disjoint hvw).mono (h3 v hb) (h3 w hc)

theorem Placed.free (hε : 0 < ε) (h : 2 * ε ≤ r) (hV : Placed L r V)
    (hp : ∀ v ∈ V, Apart r p v.1) (ha : ∃ a : Fin 3, ∀ v ∈ V, 4 * r < |p a - v.1 a|) :
    Free p r (spell L ε V) := by
  refine ⟨V.length,fun k => (V.get k).1,⟨fun k l hkl => ?_,fun b hb => ?_⟩,
    fun k => hp _ (V.get_mem k),ha.imp fun a h1 k => h1 _ (V.get_mem k)⟩
  · rcases lt_or_gt_of_ne hkl with h1 | h1
    · exact List.pairwise_iff_get.mp hV.apart k l h1
    · exact (List.pairwise_iff_get.mp hV.apart l k h1).symm
  · obtain ⟨v,hv,h1⟩ := spell_inside hε h hb
    obtain ⟨k,hk⟩ := List.mem_iff_get.mp hv
    exact ⟨k,by rwa [hk]⟩

/-- An ordinary label is the sum of its contractions. -/
theorem spell_expand (he : Expansion i j ν) (hε : 0 < ε) (hr : 8 * ε ≤ r) (hV : Placed L r V)
    (hu : ∀ v ∈ V, Apart r u v.1) (ha : ∃ a : Fin 3, ∀ v ∈ V, 4 * r < |u a - v.1 a|)
    (hL : ‖u‖ + r < L) (s : Bool) :
    Tendsto (fun R => read i j ν (.spot s u :: spell L ε V) R - (V.map fun v =>
      ‖u - v.1‖⁻¹ * read i j ν (.well s L (4 * ε) v.1 :: spell L ε V) R).sum) atTop (𝓝 0) := by
  have h1 := he V.length (fun k => (V.get k).1) (fun k => (V.get k).2) s u r ε (4 * ε) L hε le_rfl
    (by linarith) (fun k l hkl => ?_) (fun k => hu _ (V.get_mem k))
    (ha.imp fun a h1 k => h1 _ (V.get_mem k)) hL fun k => hV.inside _ (V.get_mem k)
  · simp only [← spell_eq_word] at h1
    refine h1.congr fun R => ?_
    congr 1
    exact Fin.sum_univ_fun_getElem V fun v =>
      ‖u - v.1‖⁻¹ * read i j ν (.well s L (4 * ε) v.1 :: spell L ε V) R
  · rcases lt_or_gt_of_ne hkl with h1 | h1
    · exact List.pairwise_iff_get.mp hV.apart k l h1
    · exact (List.pairwise_iff_get.mp hV.apart l k h1).symm

/-- The factor of a label of sign `s` taken at a content, `α` is the coefficient. -/
def Kind.factor (α : ℝ) (s : Bool) : Kind → ℝ
  | .double _ => 1
  | .residue s' t => if s' = !t ∧ s = !t then 2 * α else 0
  | .single t => if s = !t then 1 else 0

/-- What remains of a content after a label of sign `s` is taken at it. -/
def Kind.rest (s : Bool) : Kind → List Kind
  | .double t => [.residue s t]
  | _ => []

/-- A label taken at a content. -/
theorem spell_contract (hn : Null i j ν) (hc : Constant i j ν) (hε : 0 < ε) (hr : 8 * ε ≤ r)
    (hV : Placed L r ((p,κ) :: V)) (ha : ∃ a : Fin 3, ∀ v ∈ V, 4 * r < |p a - v.1 a|)
    (s : Bool) :
    Tendsto (fun R => read i j ν (.well s L (4 * ε) p :: spell L ε ((p,κ) :: V)) R -
      κ.factor (coefficient i j ν R) s *
        read i j ν (spell L ε ((κ.rest s).map (fun κ' => (p,κ')) ++ V)) R) atTop (𝓝 0) := by
  have h1 := (List.pairwise_cons.mp hV.apart).1
  have h2 := hV.tail
  have h3 : ‖p‖ + r < L := hV.inside (p,κ) List.mem_cons_self
  have hf := h2.free hε (by linarith) h1 ha
  have hC := h2.clear hε (by linarith)
  cases κ with
  | double t =>
    have h4 : Clear (.pole t p :: spell L ε V) := by
      have h5 : Placed L r ((p,.double t) :: V) := hV
      exact h5.clear hε (by linarith)
    have h5 := (well_change hn h4 (p := p) (s := s) (L := L) hε (by linarith : ε ≤ 4 * ε)
      (by linarith) fun b hb => ?_).neg
    · rw [neg_zero] at h5
      refine h5.congr fun R => ?_
      simp only [Kind.factor,Kind.rest,spell_cons,Kind.pieces,List.map_cons,List.map_nil,
        List.cons_append,List.nil_append]
      ring
    · rcases List.mem_cons.mp hb with rfl | hb
      · refine Set.disjoint_left.mpr fun x hx hp => ?_
        rw [show x = p from hp] at hx
        have := hx.1
        rw [sub_self,norm_zero] at this
        linarith
      · obtain ⟨v,hv,h6⟩ := spell_inside hε (by linarith : 2 * ε ≤ r) hb
        refine (ball_disjoint (h1 v hv)).mono (fun x hx => ?_) h6
        rw [mem_closedBall,dist_eq_norm]
        linarith [hx.2]
  | residue s' t =>
    refine (hc.double _ p r ε (4 * ε) s' s t L hε le_rfl (by linarith) hf hC h3).congr fun R => ?_
    simp only [Kind.factor,Kind.rest,spell_cons,Kind.pieces,List.map_nil,List.nil_append,
      List.cons_append]
    rw [read_perm (List.Perm.swap _ _ _)]
  | single t =>
    refine (hc.single _ p r (4 * ε) s t L (by linarith) (by linarith) hf hC h3).congr fun R => ?_
    simp only [Kind.factor,Kind.rest,spell_cons,Kind.pieces,List.map_nil,List.nil_append,
      List.cons_append]

/-- The windows of all residues change their scale. -/
theorem spell_scale (hn : Null i j ν) (hε : 0 < ε) (hε₀ : ε ≤ ε₀) (hr : 2 * ε₀ ≤ r)
    (hV : Placed L r V) :
    Tendsto (fun R => read i j ν (spell L ε V) R - read i j ν (spell L ε₀ V) R) atTop (𝓝 0) := by
  have hε0 := hε.trans_le hε₀
  have key (A B : List (Space × Kind)) (h : Placed L r (A ++ B)) :
      Tendsto (fun R => read i j ν (spell L ε A ++ spell L ε₀ B) R -
        read i j ν (spell L ε₀ (A ++ B)) R) atTop (𝓝 0) := by
    induction A generalizing B with
    | nil => simp [spell]
    | cons v A ih =>
      have hp : (v :: A ++ B).Perm (A ++ v :: B) := List.perm_middle.symm
      have h' : Placed L r (A ++ v :: B) :=
        ⟨(hp.pairwise_iff fun h => Apart.symm h).mp h.apart,fun w hw => h.inside w (hp.mem_iff.mpr hw)⟩
      have h1 := ih _ h'
      have h2 (R : ℕ) : read i j ν (spell L ε₀ (A ++ v :: B)) R =
          read i j ν (spell L ε₀ (v :: A ++ B)) R := read_perm (hp.symm.flatMap_right _)
      simp only [h2] at h1
      have h3 : Tendsto (fun R => read i j ν (spell L ε (v :: A) ++ spell L ε₀ B) R -
          read i j ν (spell L ε A ++ spell L ε₀ (v :: B)) R) atTop (𝓝 0) := by
        have h4 (η : ℝ) (R : ℕ) : read i j ν (spell L ε A ++ (v.2.pieces L η v.1 ++ spell L ε₀ B)) R =
            read i j ν (v.2.pieces L η v.1 ++ (spell L ε A ++ spell L ε₀ B)) R := by
          refine read_perm ?_
          simp only [← List.append_assoc]
          exact List.perm_append_comm.append_right _
        simp only [spell_cons,h4,List.append_assoc]
        obtain ⟨p,κ⟩ := v
        cases κ with
        | double t => simp [Kind.pieces]
        | single t => simp [Kind.pieces]
        | residue s t =>
          have h5 := (List.pairwise_cons.mp h.apart).1
          have h6 : Placed L r (A ++ B) := h.tail
          have h7 (b : Piece) (hb : b ∈ spell L ε A ++ spell L ε₀ B) :
              ∃ w ∈ A ++ B, b.region ⊆ closedBall w.1 r := by
            rcases List.mem_append.mp hb with hb | hb
            · obtain ⟨w,hw,h8⟩ := spell_inside hε (by linarith : 2 * ε ≤ r) hb
              exact ⟨w,List.mem_append_left _ hw,h8⟩
            · obtain ⟨w,hw,h8⟩ := spell_inside hε0 hr hb
              exact ⟨w,List.mem_append_right _ hw,h8⟩
          have h8 : Clear (.pole t p :: (spell L ε A ++ spell L ε₀ B)) := by
            have h9 := (Placed.mk (List.pairwise_append.mp h6.apart).1 fun w hw =>
              h6.inside w (List.mem_append_left _ hw)).clear hε (by linarith)
            have h10 := (Placed.mk (List.pairwise_append.mp h6.apart).2.1 fun w hw =>
              h6.inside w (List.mem_append_right _ hw)).clear hε0 hr
            refine ⟨fun b hb => ?_,List.pairwise_cons.mpr ⟨fun b hb => ?_,
              List.pairwise_append.mpr ⟨h9.2,h10.2,fun b hb c hc => ?_⟩⟩⟩
            · rcases List.mem_cons.mp hb with rfl | hb
              · trivial
              · exact (List.mem_append.mp hb).elim (h9.1 b) (h10.1 b)
            · obtain ⟨w,hw,h11⟩ := h7 b hb
              exact (ball_disjoint (h5 w hw)).mono
                (Set.singleton_subset_iff.mpr (mem_closedBall_self (by linarith))) h11
            · obtain ⟨w,hw,h11⟩ := spell_inside hε (by linarith : 2 * ε ≤ r) hb
              obtain ⟨w',hw',h12⟩ := spell_inside hε0 hr hc
              exact (ball_disjoint ((List.pairwise_append.mp h6.apart).2.2 w hw w' hw')).mono h11 h12
          have h13 : ‖p‖ + r < L := h.inside (p,.residue s t) List.mem_cons_self
          refine well_change hn h8 (p := p) hε hε₀ (by linarith) fun b hb => ?_
          rcases List.mem_cons.mp hb with rfl | hb
          · refine Set.disjoint_left.mpr fun x hx hp => ?_
            rw [show x = p from hp] at hx
            have := hx.1
            rw [sub_self,norm_zero] at this
            linarith
          · obtain ⟨w,hw,h11⟩ := h7 b hb
            refine (ball_disjoint (h5 w hw)).mono (fun x hx => ?_) h11
            rw [mem_closedBall,dist_eq_norm]
            linarith [hx.2]
      have h9 := h3.add h1
      rw [add_zero] at h9
      exact h9.congr fun R => by ring
  have h1 := key V [] (by simpa using hV)
  simpa [spell] using h1

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
