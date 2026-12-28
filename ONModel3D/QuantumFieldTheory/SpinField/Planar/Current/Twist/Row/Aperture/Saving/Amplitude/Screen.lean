module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Measure

/-! Joint measurability of the two independent continuations.
The test may depend on the losses of both middle segments, and
the excluded lists still depend on the earlier exits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude

open NonGaussian Bridge Bridge.Chain MeasureTheory
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Bridge.Graph I E) {p q r s : I → ℝ} {F G : Reading I} {u v : List I}

variable {Ω : Type*} [MeasurableSpace Ω] {f : Ω → I → ℝ}
    {D H : I → Prop} {T : Test I} {x y : I} {U V : I × I}

theorem measurable_traced' (D : I → Prop) (a : I × I)
    (F : Ω → I × I → List I → (I → ℝ) → Reading I)
    (hF : ∀ w k, Measurable fun z : Ω × (I → ℝ) × (I → ℝ) => F z.1 w k z.2.1 z.2.2)
    (hf : Measurable f) : Measurable fun ω => traced g D a (f ω) (F ω) := by
  refine measurable_step' g D a.1 (fun ω e r => step g D a.2 r fun d s =>
    F ω (e.2,d.2) (e.1++d.1) r s) (fun e => ?_) hf
  refine measurable_step' g D a.2 (fun t : Ω × (I → ℝ) => fun d s =>
    F t.1 (e.2,d.2) (e.1++d.1) t.2 s) (fun d => ?_) measurable_snd
  exact (hF (e.2,d.2) (e.1++d.1)).comp ((measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

theorem measurable_tail (a b : I × I) (j : List I) :
    Measurable fun p => tail g a b p j := by
  refine Measurable.tsum fun u => Measurable.tsum fun v => ?_
  by_cases h : Unmet (u++v) j
  · simp only [ite_eq_left h,move,mul_one,div_eq_mul_inv]
    exact ((measurable_integrate (u++v) (measurable_Z g)).mul (measurable_Z g).inv).const_mul _
  simp only [ite_eq_right h]
  exact measurable_const

/-- The contribution for fixed earlier tables, with both tail
assignments retained. -/
def payment (T : Test I) (w U V : I × I) (i j : List I) (p q : I → ℝ)
    (z : I × I) (k : List I) (r s : I → ℝ) : ℝ≥0∞ :=
  if T p r s ∧ Unmet k j then tail g z U s j * tail g w V q (i++k) else 0

theorem measurable_payment
    (ht : MeasurableSet {z : (I → ℝ) × (I → ℝ) × (I → ℝ) | T z.1 z.2.1 z.2.2})
    (w U V : I × I) (i j : List I) {d : Ω → I → ℝ} (hf : Measurable f) (hd : Measurable d)
    (a : I × I) (k : List I) :
    Measurable fun z : Ω × (I → ℝ) × (I → ℝ) =>
      payment g T w U V i j (f z.1) (d z.1) a k z.2.1 z.2.2 := by
  by_cases hk : Unmet k j
  · simp only [payment,hk,and_true]
    exact Measurable.ite (ht.preimage ((hf.comp measurable_fst).prodMk measurable_snd))
      (((measurable_tail g a U j).comp (measurable_snd.comp measurable_snd)).mul
        ((measurable_tail g w V (i++k)).comp (hd.comp measurable_fst))) measurable_const
  simp only [payment,hk,and_false,ite_false]
  exact measurable_const

def middle (H : I → Prop) (T : Test I) (z w U V : I × I)
    (i j : List I) (p q : I → ℝ) :=
  traced g H z p (payment g T w U V i j p q)

theorem measurable_middle
    (ht : MeasurableSet {z : (I → ℝ) × (I → ℝ) × (I → ℝ) | T z.1 z.2.1 z.2.2})
    (H : I → Prop) (z w U V : I × I) (i j : List I)
    {d : Ω → I → ℝ} (hf : Measurable f) (hd : Measurable d) :
    Measurable fun a => middle g H T z w U V i j (f a) (d a) :=
  measurable_traced' g H z (fun a => payment g T w U V i j (f a) (d a))
    (measurable_payment g ht w U V i j hf hd) hf

def second (D H : I → Prop) (T : Test I) (y : I) (z U V : I × I)
    (i : List I) (p : I → ℝ) :=
  traced g D (y,y) 1 fun w j _ q => middle g H T z w U V i j p q

theorem measurable_second
    (ht : MeasurableSet {z : (I → ℝ) × (I → ℝ) × (I → ℝ) | T z.1 z.2.1 z.2.2})
    (D H : I → Prop) (y : I) (z U V : I × I) (i : List I) :
    Measurable (second g D H T y z U V i) :=
  measurable_traced' g D (y,y)
    (fun p w j _ q => middle g H T z w U V i j p q)
    (fun w j => measurable_middle g ht H z w U V i j measurable_fst
      (measurable_snd.comp measurable_snd)) measurable_const

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude
end
