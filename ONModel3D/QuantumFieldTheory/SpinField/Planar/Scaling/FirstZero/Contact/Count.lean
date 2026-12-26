module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Contact.Definition

/-! Count unordered pairs of slots with intersecting supports. Every
slot is counted separately, even when several tests are identical.
Shrinking both supports cannot introduce a new contact. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Contact

open Critical
open scoped Classical

def bad : List RealTest → ℕ
  | [] => 0
  | f :: P => P.countP (fun g => decide (¬ Apart f g)) + bad P

variable {P N : List RealTest} {f g p q : RealTest}

theorem bad_perm (hp : P.Perm N) : bad P = bad N := by
  induction hp with
  | nil => rfl
  | cons f hp ih => rw [bad, bad, ih, hp.countP_eq]
  | swap f g P =>
    have he : Apart f g ↔ Apart g f := disjoint_comm
    simp only [bad, List.countP_cons, decide_eq_true_eq, he]
    omega
  | trans _ _ hi hj => exact hi.trans hj

private theorem count_mono (hp : tsupport ⇑p ⊆ tsupport ⇑f) (P : List RealTest) :
    P.countP (fun g => decide (¬ Apart p g)) ≤ P.countP (fun g => decide (¬ Apart f g)) := by
  refine List.countP_mono_left fun x _ hx => ?_
  simp only [decide_eq_true_eq] at hx ⊢
  exact fun h => hx (Disjoint.mono_left hp h)

theorem bad_lt (hfg : ¬ Apart f g) (hp : tsupport ⇑p ⊆ tsupport ⇑f)
    (hq : tsupport ⇑q ⊆ tsupport ⇑g) (h : Apart p q) (P : List RealTest) :
    bad (p::q::P) < bad (f::g::P) := by
  have h₁ := count_mono hp P
  have h₂ := count_mono hq P
  simp only [bad, List.countP_cons, decide_eq_true_eq, hfg, h, not_true_eq_false,
    not_false_eq_true, ite_false, ite_true]
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Contact
end
