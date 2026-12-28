module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Linear

/-! Integrate the two-copy inequality through the actual screen.
The forward term can forget the screen and restore both exits.
The backward term retains the two separate expenditures. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving

open MeasureTheory NonGaussian Bridge Bridge.Chain
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Bridge.Graph I E) {T : Test I} {t : ℝ}
    (hT : MeasurableSet {z : (I → ℝ) × (I → ℝ) × (I → ℝ) | T z.1 z.2.1 z.2.2})

include hT

omit [DecidableEq I] in
private theorem tested (a b c d : I → ℕ) :
    Measurable fun z : (I → ℝ) × (I → ℝ) × (I → ℝ) =>
      if T z.1 z.2.1 z.2.2 then read g z.2.2 a c * read g z.2.2 b d else 0 :=
  Measurable.ite hT (((measurable_read g _ _).mul (measurable_read g _ _)).comp
    (measurable_snd.comp measurable_snd)) measurable_const

theorem two_weighted (H : I → Prop) (z w U V : I × I) {q : I → ℝ}
    (hq : 0 ≤ q) (ht : 0 ≤ t) :
    ENNReal.ofReal (2*t) * (two g H z q fun a r s => if T q r s then
      read g s (pair a) (pair U) * read g s (pair w) (pair V) else 0) ≤
    ENNReal.ofReal (t^2) * read g q (pair z + pair w) (pair U + pair V) +
      two g H z q fun a r s => if T q r s then
        read g s (pair a + pair V) (pair w + pair U) else 0 := by
  have hf := two_restore_le g hq H z (pair w) (pair U + pair V)
  simp only [add_comm (pair w)] at hf
  refine le_trans ?_ (add_le_add (mul_le_mul_right hf _) le_rfl)
  let F := fun (a : I × I) (_ s : I → ℝ) => read g s (pair a + pair w) (pair U + pair V)
  have hm (a : I × I) : Measurable fun z : (I → ℝ) × (I → ℝ) => F a z.1 z.2 :=
    (measurable_read g _ _).comp measurable_snd
  rw [← two_scale g H q z (F := fun a r s => if T q r s then
        read g s (pair a) (pair U) * read g s (pair w) (pair V) else 0)
      (fun a => (tested g hT _ _ _ _).comp measurable_prodMk_left),
    ← two_scale g H q z hm,
    ← two_add g H q z (F := fun a r s => ENNReal.ofReal (t^2) * F a r s)
      (fun a => (hm a).const_mul _)]
  apply two_mono g hq
  intro a _ r _ s _
  by_cases h : T q r s
  · rw [ite_eq_left h,ite_eq_left h]
    exact read_weighted g s _ _ _ _ ht
  rw [ite_eq_right h,mul_zero]
  exact bot_le

omit hT in
private theorem inner_bound (D : I → Prop) (x y : I)
    (F G J : I × I → I × I → (I → ℝ) → Reading I) (c d : ℝ≥0∞)
    (hf : ∀ z w, Measurable fun a : (I → ℝ) × (I → ℝ) => F z w a.1 a.2)
    (he : ∀ z w, Measurable fun a : (I → ℝ) × (I → ℝ) => G z w a.1 a.2)
    (h : ∀ z w p, Kept D 1 p → ∀ q, Kept D 1 q →
      c * G z w p q ≤ d * F z w p q + J z w p q) :
    c * inner g D x y G ≤ d * inner g D x y F + inner g D x y J := by
  rw [← inner_scale g D x y he,← inner_scale g D x y hf,
    ← inner_add g D x y (F := fun z w p q => d * F z w p q)
      (fun z w => (hf z w).const_mul _)]
  exact inner_mono g fun z w _ _ => h z w

theorem common_weighted (D H : I → Prop) (x y : I) (U V : I × I) (ht : 0 ≤ t) :
    ENNReal.ofReal (2*t) * common g D H T x y U V ≤
      ENNReal.ofReal (t^2) * forward g D x y U V + backward g D H T x y U V := by
  let F := fun (z w : I × I) (p q : I → ℝ) =>
    read g (p*q) (pair z + pair w) (pair U + pair V)
  let G := fun (z w : I × I) (p q : I → ℝ) => two g H z (p*q) fun a r s =>
    if T (p*q) r s then read g s (pair a) (pair U) * read g s (pair w) (pair V) else 0
  have hm : Measurable fun a : (I → ℝ) × (I → ℝ) => a.1*a.2 :=
    measurable_fst.mul measurable_snd
  have hf (z w) : Measurable fun a : (I → ℝ) × (I → ℝ) => F z w a.1 a.2 :=
    (measurable_read g _ _).comp hm
  have he (z w) : Measurable fun a : (I → ℝ) × (I → ℝ) => G z w a.1 a.2 :=
    measurable_two' (Ω := (I → ℝ) × (I → ℝ)) (q := fun p => p.1*p.2) g H z (fun p a r s => if T (p.1*p.2) r s then
      read g s (pair a) (pair U) * read g s (pair w) (pair V) else 0)
      (fun a => (tested g hT (pair a) (pair w) (pair U) (pair V)).comp
        ((hm.comp measurable_fst).prodMk measurable_snd)) hm
  let J := fun (z w : I × I) (p q : I → ℝ) => two g H z (p*q) fun a r s =>
    if T (p*q) r s then read g s (pair a + pair V) (pair w + pair U) else 0
  exact inner_bound g D x y F G J (ENNReal.ofReal (2*t)) (ENNReal.ofReal (t^2)) hf he
    fun z w _ hp _ hq => two_weighted g hT H z w U V (hp.mul hq).1 ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving
