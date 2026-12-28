module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Reverse.Draw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Trace

/-! Keep the uncharged continuation in the same vacuum as the
two specified routes. In the mixed case the Wick estimate is used
only for the other two routes. It removes one ordinary pair and
retains the actual unused endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Reverse

open MeasureTheory NonGaussian Bridge Bridge.Chain
open Bridge.Chain.Signed (seen measurable_seen)
open scoped ENNReal


variable {I E : Type} [DecidableEq I] [Fintype I] [Fintype E]
    (g : Bridge.Graph I E) {q r : I → ℝ} {F K : Reading I}

omit [Fintype I] in
theorem route_mono (hq : 0 ≤ q) (z u : I × I)
    (h : ∀ r, 0 ≤ r → r ≤ q → F r ≤ K r) : route g z u F q ≤ route g z u K q :=
  Marks.below _ hq fun _ hr hu => Marks.below _ hr fun s hs hl => h s hs (hl.trans hu)

theorem route_scale (z u : I × I) (hF : Measurable F) (c : ℝ≥0∞) (q : I → ℝ) :
    route g z u (fun r => c * F r) q = c * route g z u F q := by
  rw [route,funext (act_scale (bare g z.2 u.2) hF c),act_scale _ (measurable_act _ hF)]
  rfl

theorem route_sum {J : Type} (A : Finset J) (z u : I × I) {f : J → Reading I}
    (hf : ∀ j ∈ A, Measurable (f j)) (q : I → ℝ) :
    route g z u (fun r => ∑ j ∈ A, f j r) q = ∑ j ∈ A, route g z u (f j) q := by
  rw [route,funext (Marks.act_sum (bare g z.2 u.2) A hf)]
  exact Marks.act_sum _ _ (f := fun j => act (bare g z.2 u.2) (f j))
    (fun j hj => measurable_act _ (hf j hj)) q

theorem straight_le (hr : 0 ≤ r) (hq : r ≤ q) (z u w v : I × I) :
    straight g z u w v r ≤ read g q (pair w) (pair v) *
      ∑ i : Bool, route g z (turn u i) (Z g) r := by
  rw [straight,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← route_scale g _ _ (measurable_Z g)]
  refine route_mono g hr _ _ fun s _ hs => ?_
  rw [Signed.seen_comm, Signed.seen,Signed.lift,mul_comm (Z g s)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Sector.residual_mono g (hs.trans hq) _ _)) _

theorem unused (hq : q ≤ 1) (u w : I) (v : I × I) :
    seen g (pair v) (pair (u,w)) q ≤
      ∑ k : Bool, ENNReal.ofReal (response g 1 u (get v (!k))) *
        seen g (single w) (single (get v k)) q := by
  let a := response g 1 u v.1 * response g q w v.2
  let b := response g 1 u v.2 * response g q w v.1
  have ha : 0 ≤ a := mul_nonneg (response_nonneg ..) (response_nonneg ..)
  have hb : 0 ≤ b := mul_nonneg (response_nonneg ..) (response_nonneg ..)
  have h : Sector.residual g q (pair v) (pair (u,w)) ≤ a + b := by
    rw [Sector.residual_comm,add_comm a]
    refine (Jump.wick g q w u v.1 v.2).trans ?_
    rw [response_comm g q v.1 u,response_comm g q v.2 u]
    unfold a b
    rw [mul_comm (response g 1 u v.1),mul_comm (response g 1 u v.2)]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (response_mono g hq ..) (response_nonneg ..))
      (mul_le_mul_of_nonneg_left (response_mono g hq ..) (response_nonneg ..))
  refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal h) (Z g q)).trans_eq ?_
  rw [ENNReal.ofReal_add ha hb,Fintype.sum_bool]
  simp only [a,b,ENNReal.ofReal_mul (response_nonneg ..),Signed.seen,
    Signed.lift,single,Sector.residual_single]
  change Z g q * (_ + _) =
    ENNReal.ofReal (response g 1 u v.1) * (Z g q * ENNReal.ofReal (response g q w v.2)) +
    ENNReal.ofReal (response g 1 u v.2) * (Z g q * ENNReal.ofReal (response g q w v.1))
  ring

def loose (u v : I × I) (i k : Bool) : ℝ≥0∞ :=
  ENNReal.ofReal (response g 1 (get u (!i)) (get v (!k)))

theorem mixed_le (hr : 0 ≤ r) (hq : r ≤ 1) (z u w v : I × I) (s : Bool) :
    (if s then mixed g z w u v r else mixed g z u w v r) ≤
      ∑ i : Bool, ∑ j : Bool, ∑ k : Bool, loose g u v i k *
        route g z (turn (get u i,get w j) s)
          (seen g (single (get w (!j))) (single (get v k))) r := by
  have aux (i j : Bool) :
      route g z (turn (get u i,get w j) s)
        (seen g (pair v) (pair (get u (!i),get w (!j)))) r ≤
      ∑ k : Bool, loose g u v i k * route g z (turn (get u i,get w j) s)
        (seen g (single (get w (!j))) (single (get v k))) r := by
    let h := fun k => seen g (single (get w (!j))) (single (get v k))
    refine le_trans (route_mono g hr _ _
      (K := fun p => ∑ k : Bool, loose g u v i k * h k p)
      fun p _ hp => unused g (hp.trans hq) _ _ _) ?_
    rw [route_sum g Finset.univ _ _ (f := fun k p => loose g u v i k * h k p)
      (fun k _ => (measurable_seen ..).const_mul _)]
    exact Finset.sum_le_sum fun k _ => (route_scale g _ _ (measurable_seen ..) _ _).le
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => aux i j)
  cases s with
  | false => rfl
  | true =>
    rw [ite_eq_left rfl,mixed,Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg (fun n => route g z (get w j,get u i) (seen g (pair v) n) r) (add_comm ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Reverse
end
