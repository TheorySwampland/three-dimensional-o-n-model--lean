module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Analytic

/-! Agreement at adjacent visits is preserved by the operations in the response correction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move

open Filter Asymptotics Finset Meet Series
open scoped Topology

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter ℕ} {a w : ℕ → ℝ} {x : ℕ → X} {p q : Family ℕ X E} {u : Family ℕ X X}

/-- A single evaluation at the true displacement predicts the next value to every order.
No coefficients at the next visit are compared. -/
def Adjacent (l : Filter ℕ) (w : ℕ → ℝ) (x : ℕ → X) (p : Family ℕ X E) : Prop :=
  Agree l w (values p (fun _ => x)) (fun _ n => origin (p (n+1)))

namespace Adjacent

theorem of_translates (h : Translates l w x p (fun n => p (n+1))) :
    Adjacent l w x p :=
  Agree.symm h.origin

theorem of_reading {Λ : Type*} (read : Λ → X) (t : ℕ → ℤ → Λ)
    (ho : ∀ n, origin (u n) = read (t n 1) - read (t n 0))
    (h : Agree l w (values u (fun _ => x))
      (fun _ n => read (t (n+1) 1) - read (t (n+1) 0))) :
    Adjacent l w x u :=
  h.trans (Agree.eq fun _ => Eventually.of_forall fun n => (ho (n+1)).symm)

theorem of_scale (h : Adjacent l a x p) (hw : a =O[l] w) :
    Adjacent l w x p :=
  Agree.of_scale h hw

theorem add (h : Adjacent l w x p) (h' : Adjacent l w x q) :
    Adjacent l w x (p + q) := by
  unfold Adjacent
  rw [values_add]
  exact Agree.add h h'

theorem limit (h : Adjacent l w x p) (hp : BoundedCoeff l p)
    (hw : Tendsto w l (𝓝 0)) (hx : x =O[l] w) {o : E}
    (ho : Tendsto (fun n => origin (p n)) l (𝓝 o)) :
    Tendsto (fun n => origin (p (n+1))) l (𝓝 o) := by
  obtain ⟨m,hm⟩ := (h 1).exists
  simp only [pow_one] at hm
  have hh := (jet_limit hp ho (hx.trans_tendsto hw) m).sub (hm.trans_tendsto hw)
  rw [sub_zero] at hh
  exact hh.congr fun n => sub_sub_cancel _ _

theorem bound (h : Adjacent l w x p) (hp : BoundedCoeff l p)
    (hx : Tendsto x l (𝓝 0)) :
    (fun n => origin (p (n+1))) =O[l] fun _ => (1 : ℝ) := by
  obtain ⟨m,hm⟩ := (h 0).exists
  simp only [pow_zero] at hm
  exact ((hp.jet_le hx m).sub hm).congr_left fun _ => sub_sub_cancel _ _

theorem action {A : Family ℕ X (E →L[ℝ] F)}
    (hA : Adjacent l w x A) (h : Adjacent l w x p)
    (hB : BoundedCoeff l A) (hp : BoundedCoeff l p)
    (hw : Tendsto w l (𝓝 0)) (hx : x =O[l] w) :
    Adjacent l w x (Series.apply A p) := by
  have ht := hx.trans_tendsto hw
  have he := Agree.action hA h (Eventually.of_forall fun _ => hA.bound hB ht)
    (Eventually.of_forall fun m => hp.jet_le ht m)
  refine (values_action hB hp hw (Eventually.of_forall fun _ => hx)).trans
    (he.trans (Agree.eq fun _ => Eventually.of_forall fun n => ?_))
  change _ = Series.apply A p (n+1) 0 (fun _ => 0)
  rw [Series.apply, Series.diag, sum_range_one]
  rfl

theorem chain {A : Family ℕ X (E →L[ℝ] F)} {B : Family ℕ X (X →L[ℝ] E)}
    (hA : Adjacent l w x A) (hB : Adjacent l w x B)
    (ha : BoundedCoeff l A) (hb : BoundedCoeff l B)
    (hw : Tendsto w l (𝓝 0)) (hx : x =O[l] w) :
    Adjacent l w x (A ⋄ B) := by
  have ht := hx.trans_tendsto hw
  have he := Agree.compose hA hB (Eventually.of_forall fun _ => hA.bound ha ht)
    (Eventually.of_forall fun m => hb.jet_le ht m)
  refine (values_chain ha hb hw (Eventually.of_forall fun _ => hx)).trans
    (he.trans (Agree.eq fun _ => Eventually.of_forall fun n => ?_))
  change _ = (A ⋄ B) (n+1) 0 (fun _ => 0)
  rw [Series.chain, Series.diag, sum_range_one]
  rfl

end Adjacent

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move
end
