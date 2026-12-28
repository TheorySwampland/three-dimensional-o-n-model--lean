module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Definition

/-! Joint measurability keeps all previous exit tables as parameters.
It permits a later test to compare the expenditures of two arms. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving

open MeasureTheory NonGaussian Bridge Bridge.Chain
open scoped ENNReal Classical

variable {I E : Type} [DecidableEq I] {Ω : Type*} [MeasurableSpace Ω]
    {q : Ω → I → ℝ}

theorem measurable_integrate' (u : List I) {F : Ω → Reading I}
    (hF : Measurable fun z : Ω × (I → ℝ) => F z.1 z.2) (hq : Measurable q) :
    Measurable fun ω => integrate u (F ω) (q ω) := by
  suffices h : Measurable fun z : Ω × (I → ℝ) => integrate u (F z.1) z.2 from
    h.comp (measurable_id.prodMk hq)
  induction u with
  | nil => exact hF
  | cons a u ih =>
    let X := Ω × (I → ℝ)
    let S : Set (X × ℝ) := {z | 0 < z.2 ∧ z.2 < z.1.2 a}
    have hc : Measurable fun z : X × ℝ => z.1.2 a :=
      (measurable_pi_apply a).comp (measurable_snd.comp measurable_fst)
    have hs : MeasurableSet S := by
      change MeasurableSet ({z : X × ℝ | 0 < z.2} ∩ {z | z.2 < z.1.2 a})
      exact (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd hc)
    have hu : Measurable fun z : X × ℝ => Function.update z.1.2 a z.2 :=
      (measurable_update' (X := fun _ : I => ℝ) (a := a)).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have he := ((ih.comp ((measurable_fst.comp measurable_fst).prodMk hu)).indicator hs)
      |>.lintegral_prod_right' (ν := (volume : Measure ℝ))
    convert he using 1
    funext z
    rw [integrate,primitive,← lintegral_indicator measurableSet_Ioo]
    rfl

variable [Fintype I] [Fintype E] (g : Bridge.Graph I E)

theorem measurable_move' (u : List I) {F : Ω → Reading I}
    (hF : Measurable fun z : Ω × (I → ℝ) => F z.1 z.2) (hq : Measurable q) :
    Measurable fun ω => move g u (F ω) (q ω) := by
  have hm := measurable_integrate' u (F := fun ω => Z g * F ω)
    (((measurable_Z g).comp measurable_snd).mul hF) hq
  simp only [move, div_eq_mul_inv]
  exact hm.mul ((measurable_Z g).comp hq).inv

theorem measurable_step' (D : I → Prop) (a : I) (F : Ω → Flight I → Reading I)
    (hF : ∀ e, Measurable fun z : Ω × (I → ℝ) => F z.1 e z.2) (hq : Measurable q) :
    Measurable fun ω => step g D a (q ω) (F ω) := by
  unfold step
  refine Measurable.tsum fun e => ?_
  by_cases h : First D a e
  · simp only [ite_eq_left h]
    exact (measurable_move' g e.1 (F := fun ω => F ω e) (hF e) hq).const_mul _
  simp only [ite_eq_right h]
  exact measurable_const

theorem measurable_two' (D : I → Prop) (a : I × I) (F : Ω → I × I → (I → ℝ) → Reading I)
    (hF : ∀ w, Measurable fun z : Ω × (I → ℝ) × (I → ℝ) => F z.1 w z.2.1 z.2.2)
    (hq : Measurable q) : Measurable fun ω => two g D a (q ω) (F ω) := by
  refine measurable_step' g D a.1 (fun ω e r => step g D a.2 r fun f s =>
    F ω (e.2,f.2) r s) (fun e => ?_) hq
  refine measurable_step' g D a.2 (fun z : Ω × (I → ℝ) => fun f s =>
    F z.1 (e.2,f.2) z.2 s) (fun f => ?_) measurable_snd
  exact (hF (e.2,f.2)).comp ((measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

theorem measurable_two (D : I → Prop) (a : I × I) {F : I × I → (I → ℝ) → Reading I}
    (hF : ∀ w, Measurable fun z : (I → ℝ) × (I → ℝ) => F w z.1 z.2) :
    Measurable fun q => two g D a q F :=
  measurable_two' g D a (fun _ => F) (fun w => (hF w).comp measurable_snd) measurable_id

omit [DecidableEq I] in
theorem measurable_read (a b : I → ℕ) : Measurable fun q => read g q a b :=
  (Sector.continuous_residual g a b).measurable.ennreal_ofReal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving
