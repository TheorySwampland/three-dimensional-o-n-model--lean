module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Reverse.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward.Integral

/-! Restore the independent initial prefixes. Only the term with no
marks factors into two separate root readings. All marked terms
retain the common residual clock of the forward problem. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Reverse

open MeasureTheory NonGaussian Bridge Bridge.Chain
open scoped ENNReal Classical

abbrev Interior (I : Type) := I × I → I × I → (I → ℝ) → Reading I

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]

structure Pays (g : Bridge.Graph I E) (D : I → Prop) (x y : I) (F : Interior I)
    (a : ℝ≥0∞) : Prop where
  ready : ∀ z w, Measurable fun r : (I → ℝ) × (I → ℝ) => F z w r.1 r.2
  bound : inner g D x y F ≤ a

namespace Pays

variable {g : Bridge.Graph I E} {D : I → Prop} {x y : I} {F G : Interior I} {a b : ℝ≥0∞}

theorem add (hf : Pays g D x y F a) (hg : Pays g D x y G b) :
    Pays g D x y (fun z w p q => F z w p q + G z w p q) (a+b) :=
  ⟨fun z w => (hf.ready z w).add (hg.ready z w),
    (inner_add g D x y hf.ready G).le.trans (add_le_add hf.bound hg.bound)⟩

theorem scale (hf : Pays g D x y F a) (c : ℝ≥0∞) :
    Pays g D x y (fun z w p q => c * F z w p q) (c*a) :=
  ⟨fun z w => (hf.ready z w).const_mul c,
    (inner_scale g D x y hf.ready c).le.trans (mul_le_mul_right hf.bound c)⟩

theorem sum {J : Type} (A : Finset J) {f : J → Interior I} {c : J → ℝ≥0∞}
    (hf : ∀ j ∈ A, Pays g D x y (f j) (c j)) :
    Pays g D x y (fun z w p q => ∑ j ∈ A, f j z w p q) (∑ j ∈ A, c j) :=
  ⟨fun z w => Finset.measurable_fun_sum _ fun j hj => (hf j hj).ready z w,
    (inner_finset g D x y A f fun j hj => (hf j hj).ready).le.trans
      (Finset.sum_le_sum fun j hj => (hf j hj).bound)⟩

end Pays

variable (g : Bridge.Graph I E) (D : I → Prop) (x y : I) (u v : I × I)

theorem pays_forward :
    Pays g D x y (fun z w p q => read g (p*q) (pair z + pair w) (pair u + pair v))
      (forward g D x y u v) :=
  ⟨Forward.measurable_joint g u v,le_rfl⟩

theorem at_root :
    two g D (x,x) 1 (fun z _ p => read g p (pair z) (pair u)) ≤
      read g 1 (pair (x,x)) (pair u) := by
  simpa only [zero_add] using two_restore_le g zero_le_one D (x,x) 0 (pair u)

theorem pays_untouched :
    Pays g D x y (fun z w p q =>
      read g (p*q) (pair z) (pair u) * read g (p*q) (pair w) (pair v))
      (read g 1 (pair (x,x)) (pair u) * read g 1 (pair (y,y)) (pair v)) := by
  refine ⟨fun z w => ((measurable_read g _ _).comp (measurable_fst.mul measurable_snd)).mul
    ((measurable_read g _ _).comp (measurable_fst.mul measurable_snd)),?_⟩
  refine le_trans (b := inner g D x y fun z w p q =>
    read g p (pair z) (pair u) * read g q (pair w) (pair v)) ?_ ?_
  · refine inner_mono g fun z w _ _ p hp q hq => ?_
    have hp' : p*q ≤ p := fun i => mul_le_of_le_one_right (hp.1 i) (hq.2.1 i)
    have hq' : p*q ≤ q := fun i => mul_le_of_le_one_left (hq.1 i) (hp.2.1 i)
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Sector.residual_mono g hp' _ _))
      (ENNReal.ofReal_le_ofReal (Sector.residual_mono g hq' _ _))
  refine le_trans (le_of_eq ?_) (mul_le_mul' (at_root g D x u) (at_root g D y v))
  rw [inner,mul_comm,← two_scale g D 1 (x,x) (F := fun z _ p => read g p (pair z) (pair u))
    (fun z => (measurable_read g _ _).comp measurable_snd)]
  congr 1
  funext z _ p
  rw [mul_comm]
  exact two_scale g D 1 (y,y) (F := fun w _ q => read g q (pair w) (pair v))
    (fun w => (measurable_read g _ _).comp measurable_snd) _

variable (A : Finset I) (B : I → Finset I) (m : ℝ≥0∞)

def cost :=
  2 * (read g 1 (pair (x,x)) (pair u) * read g 1 (pair (y,y)) (pair v)) +
    (4 * m⁻¹ * (∑ i : Bool, ∑ k : Bool, loose g u v i k *
      ∑ a ∈ A, forward g D x y (a,a) (get u i,get v k)) +
     2 * (m^2)⁻¹ * (read g 1 (pair u) (pair v) *
      ∑ a ∈ A, ∑ b ∈ B a, forward g D x y (a,a) (b,b)))

theorem pays_price :
    Pays g D x y (fun z w p q => price g (p*q) z w u v A B m) (cost g D x y u v A B m) :=
  ((pays_untouched g D x y u v).scale 2).add
    (((Pays.sum Finset.univ fun i _ => Pays.sum Finset.univ fun k _ =>
      (Pays.sum A fun a _ =>
        pays_forward g D x y (a,a) (get u i,get v k)).scale (loose g u v i k)).scale
        (4 * m⁻¹)).add (((Pays.sum A fun a _ => Pays.sum (B a) fun b _ =>
          pays_forward g D x y (a,a) (b,b)).scale
           (read g 1 (pair u) (pair v))).scale (2 * (m^2)⁻¹)))

variable {A B m}

theorem restore (H : I → Prop) (hm : m ≠ 0) (hM : m ≠ ⊤) {T : Test I}
    (hT : ∀ q r s, s ≤ r → r ≤ q → T q r s → Amount A B m q r s) :
    backward g D H T x y u v ≤ cost g D x y u v A B m := by
  refine le_trans ?_ (pays_price g D x y u v A B m).bound
  unfold backward screened
  refine inner_mono g fun z w _ _ p hp q hq => ?_
  exact bound g z w u v H (T := T) (hp.mul hq).1 (hp.mul hq).2.1 hm hM (hT (p*q))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Reverse
end
