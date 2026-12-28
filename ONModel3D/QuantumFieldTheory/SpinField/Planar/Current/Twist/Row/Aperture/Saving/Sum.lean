module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Linear

/-! Finite and countable tests on the two exit pairs can be
accumulated before their readings are taken. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving

open MeasureTheory NonGaussian Bridge Bridge.Chain
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Bridge.Graph I E) (D : I → Prop) (x y : I)
    {α : Type*}

theorem inner_zero : inner g D x y (fun _ _ _ _ => 0) = 0 := by
  simpa using inner_scale g D x y (F := fun _ _ _ _ => 1)
    (fun _ _ => measurable_const) 0

theorem inner_finset (U : Finset α)
    (F : α → I × I → I × I → (I → ℝ) → Reading I)
    (hF : ∀ i ∈ U, ∀ z w, Measurable fun t : (I → ℝ) × (I → ℝ) => F i z w t.1 t.2) :
    inner g D x y (fun z w p q => ∑ i ∈ U, F i z w p q) =
      ∑ i ∈ U, inner g D x y (F i) := by
  induction U using Finset.induction_on with
  | empty => simpa using inner_zero g D x y
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    rw [inner_add g D x y (F := F a) (hF a (Finset.mem_insert_self ..))]
    rw [ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]

variable [Countable α]

theorem move_sum (u : List I) (q : I → ℝ) (F : α → Reading I) (hF : ∀ j, Measurable (F j)) :
    move g u (fun r => ∑' j, F j r) q = ∑' j, move g u (F j) q := by
  have he : Z g * (fun r => ∑' j, F j r) = fun r => ∑' j, (Z g * F j) r := by
    funext r
    exact (ENNReal.tsum_mul_left).symm
  unfold move
  rw [he,integrate_sum u (f := fun j => Z g * F j)
    (fun j => (measurable_Z g).mul (hF j))]
  simp only [div_eq_mul_inv,ENNReal.tsum_mul_right]

theorem step_sum (q : I → ℝ) (F : α → Flight I → Reading I)
    (hF : ∀ i e, Measurable (F i e)) :
    step g D x q (fun e r => ∑' j, F j e r) = ∑' j, step g D x q (F j) := by
  unfold step
  refine Eq.trans ?_ (tsum_comm.symm)
  refine tsum_congr fun e => ?_
  by_cases h : First D x e
  · simp only [ite_eq_left h,move_sum g e.1 q (fun j => F j e) (fun j => hF j e),
      ENNReal.tsum_mul_left]
  simp only [ite_eq_right h,tsum_zero]

theorem two_sum (a : I × I) (q : I → ℝ)
    (F : α → I × I → (I → ℝ) → Reading I)
    (hF : ∀ i w, Measurable fun z : (I → ℝ) × (I → ℝ) => F i w z.1 z.2) :
    two g D a q (fun w r s => ∑' i, F i w r s) = ∑' i, two g D a q (F i) := by
  let K := fun i (e : Flight I) r => step g D a.2 r fun f => F i (e.2,f.2) r
  have he (i) (e : Flight I) : Measurable (K i e) :=
    measurable_step' g D a.2 (fun r f => F i (e.2,f.2) r) (fun _ => hF i _) measurable_id
  refine Eq.trans ?_ (step_sum g D a.1 q K he)
  unfold two
  congr 1
  funext e r
  exact step_sum g D a.2 r (fun i f => F i (e.2,f.2) r)
    (fun i f => (hF i _).comp measurable_prodMk_left)

theorem inner_sum
    (F : α → I × I → I × I → (I → ℝ) → Reading I)
    (hF : ∀ i z w, Measurable fun t : (I → ℝ) × (I → ℝ) => F i z w t.1 t.2) :
    inner g D x y (fun z w p q => ∑' i, F i z w p q) =
      ∑' i, inner g D x y (F i) := by
  let K := fun i z (_ p : I → ℝ) => two g D (y,y) 1 fun w _ q => F i z w p q
  refine Eq.trans ?_ (two_sum g D (x,x) 1 K (fun i => inner_measurable g D y (hF i)))
  unfold inner
  congr 1
  funext z _ p
  exact two_sum g D (y,y) 1 (fun i w _ s => F i z w p s)
    (fun i w => (hF i z w).comp (measurable_const.prodMk measurable_snd))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving
