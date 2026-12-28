module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Cut.First
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Linear

/-! Successive first exits with a terminal observation on a complete pair of arms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Cut

open MeasureTheory NonGaussian Bridge Bridge.Chain
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Bridge.Graph I E) {F : Reading I}

open Amplitude (traced before rest)

abbrev Cost (I : Type) := List I → List I → ℝ≥0∞

/-- Sum of weights on two labelled arms before imposing a stopping rule. -/
def table (a b : I × I) (p : I → ℝ) (H : Cost I) :=
  ∑' u, ∑' v, H u v * (bare g a.1 b.1 u * bare g a.2 b.2 v * move g (u++v) 1 p)

theorem measurable_move (u : List I) (hF : Measurable F) : Measurable (move g u F) :=
  (measurable_integrate u ((measurable_Z g).mul hF)).div (measurable_Z g)

theorem measurable_table (a b : I × I) (H : Cost I) :
    Measurable fun p => table g a b p H :=
  Measurable.tsum fun u => Measurable.tsum fun v =>
    ((measurable_move g (u++v) (F := 1) measurable_const).const_mul _).const_mul _

theorem move_cat (u v : List I) (F : Reading I) :
    move g u (move g v F) = move g (u++v) F := by
  have he : Z g * move g v F = integrate v (Z g * F) := by
    funext q
    exact ENNReal.mul_div_cancel (Z_pos g q).ne' (Z_top g q)
  funext p
  rw [move,he,move,Signed.integrate_append]

theorem move_series {A : Type} [Countable A] (u : List I)
    {f : A → Reading I} (hf : ∀ i, Measurable (f i)) (p : I → ℝ) :
    move g u (fun r => ∑' i, f i r) p = ∑' i, move g u (f i) p := by
  have he : Z g * (fun r => ∑' i, f i r) = fun r => ∑' i, (Z g * f i) r := by
    funext q
    simp only [Pi.mul_apply, ENNReal.tsum_mul_left]
  rw [move,he,integrate_sum u (fun i => (measurable_Z g).mul (hf i))]
  simp only [move,div_eq_mul_inv,ENNReal.tsum_mul_right]

theorem move_table (u : List I) (a b : I × I) (p : I → ℝ) (H : Cost I) :
    move g u (fun r => table g a b r H) p =
      ∑' v, ∑' w, H v w *
        (bare g a.1 b.1 v * bare g a.2 b.2 w * move g (u++(v++w)) 1 p) := by
  let J (v w : List I) (r : I → ℝ) := H v w *
    (bare g a.1 b.1 v * bare g a.2 b.2 w * move g (v++w) 1 r)
  have hm (v w : List I) : Measurable (J v w) :=
    ((measurable_move g (v++w) (F := 1) measurable_const).const_mul _).const_mul _
  unfold table
  rw [move_series g u (f := fun v r => ∑' w, J v w r)
    (fun v => Measurable.tsum (hm v))]
  refine tsum_congr fun v => ?_
  rw [move_series g u (hm v)]
  refine tsum_congr fun w => ?_
  have hu := measurable_move g (v++w) (F := 1) measurable_const
  unfold J
  rw [move_scale g p u (hu.const_mul _),move_scale g p u hu,move_cat]

theorem step_series (D : I → Prop) (x : I) (p : I → ℝ) (f : Flight I → Reading I) :
    step g D x p f = ∑' e : Flight I, Cut.prefix g D x e.2 e.1 * move g e.1 (f e) p := by
  refine tsum_congr fun e => ?_
  by_cases h : First D x e <;> simp [Cut.prefix,h]

/-- For tests of the common final table, the two successive
prefixes cost a single integral over their concatenated lists. -/
theorem traced_series (D : I → Prop) (a : I × I) (p : I → ℝ)
    (f : I × I → List I → Reading I) (hf : ∀ z w, Measurable (f z w)) :
    traced g D a p (fun z w _ => f z w) =
      ∑' e : Flight I, ∑' d : Flight I,
        Cut.prefix g D a.1 e.2 e.1 * Cut.prefix g D a.2 d.2 d.1 *
          move g (e.1++d.1) (f (e.2,d.2) (e.1++d.1)) p := by
  rw [traced,step_series]
  refine tsum_congr fun e => ?_
  simp only [step_series]
  let J (d : Flight I) (r : I → ℝ) :=
    Cut.prefix g D a.2 d.2 d.1 * move g d.1 (f (e.2,d.2) (e.1++d.1)) r
  have hm (d : Flight I) : Measurable (J d) :=
    (measurable_move g _ (hf _ _)).const_mul _
  rw [move_series g _ hm,← ENNReal.tsum_mul_left]
  refine tsum_congr fun d => ?_
  unfold J
  rw [move_scale g _ _ (measurable_move g _ (hf _ _)), move_cat, mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Cut
end
