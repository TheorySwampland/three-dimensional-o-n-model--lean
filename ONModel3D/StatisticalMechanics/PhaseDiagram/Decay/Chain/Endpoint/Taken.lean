module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Leg
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Constant.Room

/-! The words left after two ordinary labels are taken at double labels: both at one of
them, one at a double label of the same sign, and one at each of two double labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory Metric Set
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {n : ℕ}
  {c : Fin n → Space} {t : Fin n → Bool} {p q : Space} {s s' τ τ' : Bool} {r ε : ℝ} {L : ℕ}

theorem read_empty (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) :
    read i j ν [] R = 1 := by simp [read,mean,value]

/-- The same label with the other sign. -/
def Piece.flip : Piece → Piece
  | .pole s p => .pole (!s) p
  | .spot s p => .spot (!s) p
  | .wave s L f => .wave (!s) L f

theorem read_flip (W : List Piece) (R : ℕ) : read i j ν (W.map Piece.flip) R = read i j ν W R := by
  have h1 (s : Bool) (z : ℂ) : signed (!s) z = conj (signed s z) := by cases s <;> simp [signed]
  have h2 (a : Piece) (σ : SpinConfiguration N) :
      (a.flip.atom R).value i j ν R σ = conj ((a.atom R).value i j ν R σ) := by
    cases a <;> simp only [Piece.flip,Piece.atom,Atom.value,h1,map_div₀,Complex.conj_ofReal]
  have h3 (σ : SpinConfiguration N) : value i j ν R ((W.map Piece.flip).map (Piece.atom R)) σ =
      conj (value i j ν R (W.map (Piece.atom R)) σ) := by
    simp only [value,List.map_map,map_list_prod]
    exact congrArg List.prod (List.map_congr_left fun a _ => h2 a σ)
  simp only [read,mean,h3,integral_conj,Complex.conj_re]

/-- The points `p` and `c` with room of size `r` in the box of radius `L`. -/
structure Place (r : ℝ) (L : ℕ) (p : Space) (c : Fin n → Space) : Prop where
  pos : 0 < r
  far : ∀ k l, k ≠ l → Far r (c k) (c l)
  away : ∀ k, Far r p (c k)
  size : ‖p‖ + r < L
  bound : ∀ k, ‖c k‖ + r < L

theorem Place.cons (hp : Place r L p c) (hq : Place r L q c) (h : Far r p q) :
    Place r L p (Fin.cons q c : Fin (n + 1) → Space) where
  pos := hp.pos
  far k l := by
    refine Fin.cases ?_ (fun k => ?_) k <;> refine Fin.cases ?_ (fun l => ?_) l
    · exact fun h => absurd rfl h
    · exact fun _ => hq.away l
    · exact fun _ => (hq.away k).symm
    · exact fun h => hp.far k l fun e => h (by rw [e])
  away k := by
    refine Fin.cases ?_ (fun k => ?_) k
    · exact h
    · exact hp.away k
  size := hp.size
  bound k := by
    refine Fin.cases ?_ (fun k => ?_) k
    · exact hq.size
    · exact hp.bound k

theorem Far.disjoint (hr : 0 < r) (h : Far r p q) :
    Disjoint (closedBall p r) (closedBall q r) := by
  refine closedBall_disjoint_closedBall ?_
  rw [dist_eq_norm]
  linarith [h.norm]

theorem Place.region (h : Place r L p c) (hε : 0 < ε) (h2 : 2 * ε ≤ r) (κ : Kind) :
    ∀ a ∈ κ.pieces L ε p ++ poleWord c t, ∃ k, a.region ⊆
      closedBall ((Fin.cons p c : Fin (n + 1) → Space) k) r := by
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact ⟨0,(Kind.inside hε L κ a ha).trans (closedBall_subset_closedBall (by linarith))⟩
  · obtain ⟨k,hk⟩ := poleWord_region h.pos a ha
    exact ⟨k.succ,hk⟩

theorem Place.clear (h : Place r L p c) (hε : 0 < ε) (h2 : 2 * ε ≤ r) (κ : Kind) :
    Clear (κ.pieces L ε p ++ poleWord c t) := by
  refine (Kind.clear hε (by linarith [h.size]) κ).append (poleWord_clear h.pos h.far) fun a ha b hb => ?_
  obtain ⟨k,hk⟩ := poleWord_region h.pos b hb
  exact ((h.away k).disjoint h.pos).mono
    ((Kind.inside hε L κ a ha).trans (closedBall_subset_closedBall (by linarith))) hk

/-- Both ordinary labels at one double label. -/
theorem both_taken (hk : Constant i j ν) (h : Place r L p c) (hε : 0 < ε) (hr : 32 * ε ≤ r)
    (s s' τ : Bool) (t : Fin n → Bool) :
    Tendsto (fun R => read i j ν (.well s' L (16 * ε) p :: .well s L (4 * ε) p :: .pole τ p ::
      poleWord c t) R - (if s = !τ ∧ s' = !τ then 2 * coefficient i j ν R else 0) *
        read i j ν (poleWord c t) R) atTop (𝓝 0) := by
  refine (hk.double (poleWord c t) p r (4 * ε) (16 * ε) s s' τ L (by linarith) (by linarith)
    (by linarith) (free_of h.pos h.far h.away (poleWord_region h.pos)) (poleWord_clear h.pos h.far)
    h.size).congr fun R => ?_
  rw [read_perm (List.Perm.swap _ _ _)]

/-- An ordinary label at a double label of the same sign. -/
theorem same_taken (hx : Exclude i j ν) (hp : Place r L p c) (hq : Place r L q c) (hpq : Far r p q)
    {e e' : ℝ} (he : 0 < e) (h2 : 2 * e ≤ r) (he' : 0 < e') (h2' : 2 * e' ≤ r) (s s' τ : Bool)
    (t : Fin n → Bool) : Tendsto (read i j ν (.well s L e p :: .pole s p ::
      .well s' L e' q :: .pole τ q :: poleWord c t)) atTop (𝓝 0) :=
  hx (Kind.pieces L e' q (.residue s' τ) ++ poleWord c t) p r e s L he h2
    (free_of hp.pos (hp.cons hq hpq).far (hp.cons hq hpq).away (hq.region he' h2' _))
    (hq.clear he' h2' _) hp.size

/-- The scales of two residues change freely. -/
theorem change_taken (hn : Null i j ν) (hp : Place r L p c) (hq : Place r L q c) (hpq : Far r p q)
    {e e' : ℝ} (he : 0 < e) (h2 : 4 * e ≤ r) (he' : 0 < e') (h2' : 4 * e' ≤ r) (hε : 0 < ε)
    (hr : 4 * ε ≤ r) (s s' τ τ' : Bool) (t : Fin n → Bool) :
    Tendsto (fun R => read i j ν (.well s L e p :: .pole τ p :: .well s' L e' q :: .pole τ' q ::
      poleWord c t) R - read i j ν (.well s L ε p :: .pole τ p :: .well s' L ε q :: .pole τ' q ::
        poleWord c t) R) atTop (𝓝 0) := by
  have hs : closedBall p (r / 2) ⊆ closedBall p r :=
    closedBall_subset_closedBall (by linarith [hp.pos])
  have hs' : closedBall q (r / 2) ⊆ closedBall q r :=
    closedBall_subset_closedBall (by linarith [hp.pos])
  have h1 := change_one (L := L) hn (hq.clear (t := t) he' (by linarith) (.residue s' τ')) (p := p) (s := r / 2)
    (by linarith [hp.size]) (fun b hb => by
      obtain ⟨k,hk⟩ := hq.region he' (by linarith) (.residue s' τ') b hb
      exact ((((hp.cons hq hpq).away k).disjoint hp.pos).mono hs hk).symm) he (by linarith) hε
      (by linarith) (.residue s τ)
  have h3 := change_one (L := L) hn (hp.clear (t := t) hε (by linarith) (.residue s τ)) (p := q) (s := r / 2)
    (by linarith [hq.size]) (fun b hb => by
      obtain ⟨k,hk⟩ := hp.region hε (by linarith) (.residue s τ) b hb
      exact ((((hq.cons hp hpq.symm).away k).disjoint hp.pos).mono hs' hk).symm) he' (by linarith) hε
      (by linarith) (.residue s' τ')
  have h4 := h1.add h3
  rw [add_zero] at h4
  refine h4.congr fun R => ?_
  have e1 (e : ℝ) : read i j ν ((Kind.residue s' τ').pieces L e' q ++ poleWord c t ++
      (Kind.residue s τ).pieces L e p) R = read i j ν (.well s L e p :: .pole τ p ::
        .well s' L e' q :: .pole τ' q :: poleWord c t) R := read_perm List.perm_append_comm
  have e2 (e : ℝ) : read i j ν ((Kind.residue s τ).pieces L ε p ++ poleWord c t ++
      (Kind.residue s' τ').pieces L e q) R = read i j ν (.well s L ε p :: .pole τ p ::
        .well s' L e q :: .pole τ' q :: poleWord c t) R := by
    refine read_perm ?_
    rw [List.append_assoc]
    exact List.perm_append_comm.append_left _
  rw [e1,e1,e2,e2]
  ring


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
