module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Length.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Wall

/-! Count the largest single ordinary word by the number of endpoints.
In particular the length bound is uniform along an entire family of bridges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic.Length

open Finset Cut Network Network.Diagram
open Network.Diagram.Forest (subtree children roots)
open scoped Classical

variable {s : Shape} {α β κ : Type} [Fintype κ] {L : ℕ} {A B H : ℝ}
    {x : Data s} {S : Scheme s α β κ}

theorem branch (h : S.Bounded L H) (hx : Valid A B x) (ha : 1 < A) (hb : A^2 < B)
    (i : Branch s) :
    Span (S.branch A B x i) (∑ _ ∈ subtree A B x univ i, (L+1))
      (L + ∑ _ ∈ subtree A B x univ i, (L+1)) := by
  suffices hv : ∀ n, ∀ i : Branch s, (subtree A B x univ i).card ≤ n →
      Span (S.branch A B x i) (∑ _ ∈ subtree A B x univ i, (L+1))
        (L + ∑ _ ∈ subtree A B x univ i, (L+1)) from hv _ i le_rfl
  intro n
  induction n with
  | zero =>
    intro j hj
    have hj' : j ∈ subtree A B x univ j :=
      Forest.mem_subtree.mpr ⟨mem_univ _,Or.inl rfl⟩
    exact ((card_pos.mpr ⟨j,hj'⟩).not_ge hj).elim
  | succ n ih =>
    intro j hj
    rw [S.branch_eq ha hb x,← Forest.sum_subtree hx ha hb (mem_univ j) (fun _ => L+1)]
    cases j with
    | inl j =>
      rw [Forest.no_child_leg ha hb j,Scheme.step,sum_empty,add_zero]
      exact (Span.word _).mono (by rw [Multiset.card_singleton]; omega) le_rfl
    | inr j =>
      let D := children A B x univ (some (.inr j))
      have hm := merge (D := D) (p := S.branch A B x)
        (m := fun i => ∑ _ ∈ subtree A B x univ i, (L+1)) (L := L) fun i hi =>
          ih i (Nat.le_of_lt_succ ((Forest.child_subtree_card_lt ha hb hi).trans_le hj))
      rw [Scheme.step]
      exact packet _ (h j) (by omega) (hm.mono (Nat.le_add_left ..) (Nat.add_le_add_left
        (Nat.le_add_left ..) _))

theorem program (h : S.Bounded L H) (hx : Valid A B x) (ha : 1 < A) (hb : A^2 < B) :
    Span (S.program A B x) (endpoints s * (L+1)) (L + endpoints s * (L+1)) := by
  have hp := merge (D := roots A B x univ) (p := S.branch A B x)
    (m := fun i => ∑ _ ∈ subtree A B x univ i, (L+1)) (L := L) fun i _ => branch h hx ha hb i
  rw [Forest.sum_roots_subtree hx ha hb univ (fun _ => L+1)] at hp
  simpa only [Scheme.program,sum_const,card_univ,smul_eq_mul,Forest.card_branch] using hp

def limit (L N : ℕ) := L + (N+1)*(L+1)

variable {F : Flow.Frame κ} {t : F.Tone} {b : Flow.Mark.Book κ} {N : ℕ}

theorem factor (h : (b.scheme (Contact.form t)).Bounded L H)
    (ha : 1 < F.protect) (hb : F.protect^2 < F.ratio.val) (ht : t.val.val.1 ≤ N)
    (i : (Contact.code b t).I) {w : Contact.Words t}
    (hw : Sum.inl w ∈ (Contact.code b t).factors i) : w.card ≤ limit L N := by
  have hv : Diagram.Valid F.protect F.ratio.val (Tree.drawing t.val.val) :=
    Flow.valid_draw ha.le (one_le_pow₀ F.period_gt.le) hb (fun _ => rfl) t.val.property.1
  have hs := program h hv ha hb
  have he : endpoints (Contact.form t) ≤ N+1 :=
    (Flow.endpoints_form _).trans_le (ht.trans (Nat.le_succ _))
  exact (hs.factor (Nat.le_add_left ..) i hw).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ he) _)

omit [Fintype κ] in
theorem wall {W : Wall α β κ} (h : W.Bounded L H) :
    W.Checks (fun w => w.card ≤ limit L N) := by
  intro i j z
  have ht := (Span.budget ((h.outside i).mul (h.inside j))).free z
  exact ht.trans (Nat.add_le_add_left ((Nat.le_succ L).trans
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic.Length
end
