module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Scan.History

/-! The read set and the decision depend only on past coins and rows already read. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Scan

open Moderate MeasureTheory
open QuantumFieldTheory.SpinField.Critical.Charge (spinProj)

variable {N : ℕ+} {a b : Fin N} {T : Type} [Fintype T] [DecidableEq T] {R : ℕ}
  (hab : a ≠ b) (H : (Vertex T → Spin N) → ℝ) (P : Plan T R) (ω : Tape T R)
  (σ : Vertex T → Spin N)

omit [DecidableEq T] in
theorem stage_le {i j : Slot T R} (h : i < j) : stage i ≤ stage j := by
  exact (Prod.Lex.toLex_lt_toLex.mp h).elim le_of_lt fun p => p.1.le

theorem read_mono {i j : Slot T R} (h : i ≤ j) :
    read hab H P ω σ i ⊆ read hab H P ω σ j := by
  intro v hv
  obtain ⟨k, hk, he⟩ := (mem_read hab H P ω σ i v).mp hv
  exact (mem_read hab H P ω σ j v).mpr ⟨k, hk.trans_le h, he⟩

theorem read_subset (i : Slot T R) :
    read hab H P ω σ i ⊆ chosen (fun x => decide (∃ r ≤ stage i, ω r x = true)) := by
  intro v hv
  obtain ⟨j, hj, rfl, _, hb⟩ := (mem_read hab H P ω σ i v).mp hv
  exact Finset.mem_map.mpr ⟨P.site j, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, decide_eq_true ⟨stage j, stage_le hj, hb⟩⟩, rfl⟩

theorem pending {i : Slot T R} (h : enter hab H P ω σ i) :
    .inr (P.site i) ∉ read hab H P ω σ i := by
  intro hv
  obtain ⟨j, hj, he, ha, _⟩ := (mem_read hab H P ω σ i _).mp hv
  exact h j hj (Sum.inr.inj he).symm ha

theorem earlier (ω' : Tape T R) (τ : Vertex T → Spin N) (i : Slot T R)
    (hw : ∀ j < i, P.bit ω j = P.bit ω' j)
    (hs : ∀ v ∈ read hab H P ω σ i, spinProj a b (σ v) = spinProj a b (τ v)) :
    read hab H P ω' τ i = read hab H P ω σ i ∧
    (enter hab H P ω' τ i ↔ enter hab H P ω σ i) ∧
    (accept hab H P ω' τ i ↔ accept hab H P ω σ i) := by
  induction i using (wellFounded_lt (α := Slot T R)).induction with
  | h i ih =>
    have ha (j) (hj : j < i) : accept hab H P ω' τ j ↔ accept hab H P ω σ j :=
      (ih j hj (fun k hk => hw k (hk.trans hj))
        (fun v hv => hs v (read_mono hab H P ω σ hj.le hv))).2.2
    have hr : read hab H P ω' τ i = read hab H P ω σ i := by
      ext v
      rw [mem_read, mem_read]
      exact exists_congr fun j => and_congr_right fun hj =>
        and_congr_right fun _ => and_congr (ha j hj) (by rw [hw j hj])
    have he : enter hab H P ω' τ i ↔ enter hab H P ω σ i :=
      forall_congr' fun j => forall_congr' fun hj => imp_congr_right fun _ => not_congr (ha j hj)
    refine ⟨hr,he,?_⟩
    rw [accept_iff,accept_iff,hr,he,Record.known_look hab σ τ hs]

theorem adapted_read (i : Slot T R) :
    Adapted a b fun σ => read hab H P ω σ i :=
  fun σ τ h => (earlier hab H P ω σ ω τ i (fun _ _ => rfl) h).1

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Scan
end
