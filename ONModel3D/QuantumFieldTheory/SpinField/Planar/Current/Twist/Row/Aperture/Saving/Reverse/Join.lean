module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Reverse.Integral

/-! Concatenate both stopped arms with their prescribed tails.
Marks are measured only on the portions disclosed before the exits.
Each of the four choices of the marked arms has the same
concatenation inequality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Reverse

open MeasureTheory NonGaussian Bridge Bridge.Chain
open Bridge.Chain.Signed (seen measurable_seen)
open scoped ENNReal


variable {I E : Type} [DecidableEq I] [Fintype I] [Fintype E]
    (g : Bridge.Graph I E) (H : I → Prop) {q : I → ℝ} {F : Reading I}

theorem join (x b : I) (k : Option I) (hf : Measurable F) (q : I → ℝ) :
    (∑ z, act (charge k (Cut.prefix g H x z)) (act (bare g z b) F) q) ≤
      act (charge k (bare g x b)) F q := by
  cases k with
  | none => exact Cut.join_le g H x b hf q
  | some a =>
    simp only [charge,Marks.atSite_eq _ _ (measurable_act _ hf),Marks.atSite_eq _ _ hf]
    exact Cut.join_timed_le g H x b a hf q

def action (q : I → ℝ) (u : I × I) (k : Option I × Option I) (F : Reading I) :
    Middle I := fun z r s =>
  tick k.1 q r * (tick k.2 r s * route g z u F s)

theorem action_act (q : I → ℝ) (u v : I × I) (k : Option I × Option I)
    (hf : Measurable F) (b : Kernel I) (r : I → ℝ) :
    act b (action g q u k F v r) r =
      tick k.1 q r * act (charge k.2 b) (route g v u F) r := by
  rw [charge_act _ _ (measurable_route g _ _ hf)]
  exact act_scale _ ((measurable_tick _ _).mul (measurable_route g _ _ hf)) _ _

private theorem join_inner (i : I) (z u : I × I) (k : Option I × Option I)
    (hf : Measurable F) (hq : 0 ≤ q) :
    (∑ j, act (charge k.1 (Cut.prefix g H z.1 i))
      (act (charge k.2 (Cut.prefix g H z.2 j)) (route g (i,j) u F)) q) ≤
    act (charge k.1 (Cut.prefix g H z.1 i))
      (act (bare g i u.1) (act (charge k.2 (bare g z.2 u.2)) F)) q := by
  let f (j : I) := act (charge k.2 (Cut.prefix g H z.2 j)) (route g (i,j) u F)
  rw [← Marks.act_sum _ Finset.univ (f := f)
    (fun j _ => measurable_act _ (measurable_route g _ _ hf))]
  refine Marks.below _ hq fun r _ _ => ?_
  refine le_trans ?_ (congrFun (act_comm _ _ hf) r).le
  refine le_trans ?_ (join g H z.2 u.2 k.2 (measurable_act (bare g i u.1) hf) r)
  exact Finset.sum_le_sum fun j _ => le_of_eq
    (congrArg (fun A => act (charge k.2 (Cut.prefix g H z.2 j)) A r)
      (act_comm (bare g i u.1) (bare g j u.2) hf))

theorem collect (z u : I × I) (k : Option I × Option I) (hf : Measurable F) (hq : 0 ≤ q) :
    Covers g H z q (action g q u k F) (finishPair g z u k F q) := by
  refine ⟨fun v r => ((measurable_tick _ r).mul (measurable_route g v u hf)).const_mul _,?_,?_⟩
  · intro v b
    simp only [action_act g q u v k hf]
    exact (measurable_tick _ _).mul (measurable_act _ (measurable_route g _ _ hf))
  refine le_trans ?_ (join g H z.1 u.1 k.1
    (measurable_act (charge k.2 (bare g z.2 u.2)) hf) q)
  refine Finset.sum_le_sum fun i _ => le_trans ?_ (join_inner g H i z u k hf hq)
  refine Finset.sum_le_sum fun j _ => le_of_eq ?_
  rw [charge_act _ _ (measurable_act _ (measurable_route g _ _ hf))]
  exact congrArg (fun A => act (Cut.prefix g H z.1 i) A q)
    (funext (action_act g q u (i,j) k hf (Cut.prefix g H z.2 j)))

theorem intact (z u : I × I) (i : Bool) (hq : 0 ≤ q) :
    Covers g H z q (fun v _ => route g v (turn u i) (Z g)) (seen g (pair z) (pair u) q) := by
  have h := collect g H z (turn u i) (none,none) (measurable_Z g) hq
  rw [show action g q (turn u i) (none,none) (Z g) =
    (fun v (_ : I → ℝ) => route g v (turn u i) (Z g)) from by
      funext v r s; simp only [action,tick,one_mul]] at h
  refine h.mono ?_
  rw [split_pair g hq]
  exact Finset.single_le_sum (f := fun j => route g z (turn u j) (Z g) q)
    (fun _ _ => zero_le) (Finset.mem_univ i)

theorem one_mark (z w : I × I) (u v x : I) (s : Bool) (hq : 0 ≤ q) :
    Covers g H z q (action g q (turn (u,w.1) s) (turn (none,some x) s)
      (seen g (single w.2) (single v)))
      (seen g (pair z + pair w) (pair (x,x) + pair (u,v)) q) :=
  (collect g H z _ _ (measurable_seen ..) hq).mono (close_single g hq z w u v x s)

theorem both_marks (z w a : I × I) (hq : 0 ≤ q) :
    Covers g H z q (action g q w (some a.1,some a.2) (Z g))
      (seen g (pair z + pair w) (pair (a.1,a.1) + pair (a.2,a.2)) q) :=
  (collect g H z _ _ (measurable_Z g) hq).mono (close_double g hq z w a)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Reverse
end
