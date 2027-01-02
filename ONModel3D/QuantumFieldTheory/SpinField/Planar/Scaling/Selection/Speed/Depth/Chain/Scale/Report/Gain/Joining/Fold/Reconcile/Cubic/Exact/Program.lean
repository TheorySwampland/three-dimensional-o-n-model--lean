module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Exact.Merge

/-! Prove the exact identity before any error estimate, using the same
template book and the pullback of the entire rotated diagram. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic.Exact

open Finset Network Diagram WordJet PowerSeries
open Diagram.Forest (roots children subtree)
open Network.Flow.Mark (Book)
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped Classical Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ]
    {s s' : Shape} {x : Data s} {y : Data s'} {a : Group3}
    {b : Book κ} {T : Matrix κ κ ℝ} {A B : ℝ}

namespace Rotation

variable (h : Rotation b a T) (p : Motion a x y) (g : ReadingAt s')
    (hx : Valid A B x) (ha : 1 < A) (hb : A^2 < B)
include h hx ha hb

set_option maxHeartbeats 1250000 in
theorem branch (i : Branch s) :
    carry p (value b (pull p g) ((b.scheme s).branch A B x i)) =
      C (∏ j ∈ subtree A B x univ i, component a x j) •
        value b g ((b.scheme s').branch A B y (p.vertex i)) := by
  let P := (b.scheme s).branch A B x
  let Q := (b.scheme s').branch A B y
  suffices he : ∀ n, ∀ i : Branch s, (subtree A B x univ i).card ≤ n →
      carry p (value b (pull p g) (P i)) =
        C (∏ j ∈ subtree A B x univ i, component a x j) • value b g (Q (p.vertex i))
      from he _ i le_rfl
  intro n
  induction n with
  | zero =>
    intro j hj
    have hj' : j ∈ subtree A B x univ j := Forest.mem_subtree.mpr ⟨mem_univ _,Or.inl rfl⟩
    exact ((card_pos.mpr ⟨j,hj'⟩).not_ge hj).elim
  | succ n ih =>
    intro j hj
    have hp : P = (b.scheme s).step A B x P := (b.scheme s).branch_eq ha hb x
    have hq : Q = (b.scheme s').step A B y Q := (b.scheme s').branch_eq ha hb y
    rw [hp,hq,subtree_factor hx ha hb j]
    cases j with
    | inl j =>
      rw [Forest.no_child_leg ha hb,prod_empty,mul_one,p.vertex_leg,Cut.Scheme.step,Cut.Scheme.step]
      exact signed_leg p g b j
    | inr j =>
      rw [p.vertex_ring,Cut.Scheme.step,Cut.Scheme.step,p.length,component,one_mul]
      refine h.packet p g j _ _ (merge_eq p g b _ _ P Q _ ?_ ?_)
      · exact p.children A B (some (.inr j))
      intro i hi
      exact ih i (Nat.le_of_lt_succ ((Forest.child_subtree_card_lt ha hb hi).trans_le hj))

theorem program :
    carry p (value b (pull p g) ((b.scheme s).program A B x)) =
      C (∏ i, component a x i) • value b g ((b.scheme s').program A B y) := by
  rw [← root_factor hx ha hb (component a x)]
  exact merge_eq p g b _ _ _ _ _ (p.roots A B) (fun i _ => h.branch p g hx ha hb i)

end Rotation

variable {F : Flow.Frame κ} {t : F.Tone}

theorem identity (h : Rotation b a T) (ha : 1 < F.protect) (hb : F.protect^2 < F.ratio.val)
    (t : F.Tone) (g : Contact.Words (tone a t) → Direction) :
    (Contact.code b t).finish C (Contact.fill b t (pull (motion a t) g)) =
      C (Flow.Mark.Orbit.polarity a.2 t.val.val) *
        (Contact.code b (tone a t)).finish C (Contact.fill b (tone a t) g) := by
  have hv : Diagram.Valid F.protect F.ratio.val (Tree.drawing t.val.val) :=
    Flow.valid_draw ha.le (one_le_pow₀ F.period_gt.le) hb (fun _ => rfl) t.val.property.1
  rw [← closed,← closed,pair]
  have he := h.program (motion a t) g hv ha hb
  rw [polarity a t.val.val] at he
  change carry (motion a t) (value b (pull (motion a t) g) (Contact.code b t)) =
    C (Flow.Mark.Orbit.polarity a.2 t.val.val) • value b g (Contact.code b (tone a t)) at he
  rw [he,map_smul,smul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic.Exact
end
