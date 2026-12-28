module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Factor

/-! Exact disintegration into the two exterior words and an
ordinary bridge with the remaining radii. The residual vacuum
multiplies the middle law for both the hit and time readings. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact

open MeasureTheory NonGaussian Bridge Bridge.Chain
open scoped ENNReal Classical

variable {I E : Type} [DecidableEq I] [Fintype E] [Fintype I]
  {D : I → Prop} {F : Reading I} (g : Bridge.Graph I E)

@[expose] noncomputable def middleLaw (a b : I) (V : Kernel I) (F : Reading I) (r : I → ℝ) :=
  Z g r * ∑' w, V w * Marked.read g r a b F w

@[expose] noncomputable def cutLaw (a b : I) (V : Kernel I) (F : Reading I) (p q : Prefix D) :=
  ∑' w, if Middle p q w then V w * Marked.read g 1 a b F (splice p q w) else 0

theorem measurable_middle (a b : I) (V : Kernel I) (hf : Measurable F) :
    Measurable (middleLaw g a b V F) :=
  (measurable_Z g).mul (Measurable.tsum fun w =>
    (Marked.measurable_read g a b hf w).const_mul _)

theorem disintegrate (a b : I) (V : Kernel I) (hf : Measurable F) (p q : Prefix D) :
    Z g 1 * cutLaw g a b V F p q = (edge g a p * edge g b q) *
      integrate (p.val.1 ++ q.val.1) (middleLaw g p.val.2 q.val.2 V F) 1 := by
  let L (w : List I) (r : I → ℝ) :=
    (V w * bare g p.val.2 q.val.2 w) * integrate w (Z g * F) r
  have hL (w : List I) : Measurable (L w) :=
    (measurable_integrate w ((measurable_Z g).mul hf)).const_mul _
  have he : middleLaw g p.val.2 q.val.2 V F = fun r => ∑' w, L w r := by
    funext r
    rw [middleLaw,← ENNReal.tsum_mul_left]
    exact tsum_congr fun w => by unfold L; rw [mul_left_comm,← bare_word g hf,mul_assoc]
  rw [he,integrate_sum _ hL,cutLaw,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left]
  refine tsum_congr fun w => ?_
  unfold L
  rw [integrate_smul _ (measurable_integrate _ ((measurable_Z g).mul hf))]
  by_cases hm : Middle p q w
  · rw [ite_eq_left hm,mul_left_comm (Z g 1),← bare_word g hf,
      bare_splice g a b hm,integrate_splice ((measurable_Z g).mul hf)]
    ac_rfl
  rw [ite_eq_right hm,show bare g p.val.2 q.val.2 w = 0 from
    Classical.byContradiction fun hn => hm (middle_of_bare g p q hn)]
  simp

omit [Fintype I] in
theorem integrate_finset {J : Type} (W : Finset J) (L : J → Reading I)
    (hl : ∀ x, Measurable (L x)) (v : List I) (u : I → ℝ) :
    integrate v (fun r => ∑ x ∈ W, L x r) u = ∑ x ∈ W, integrate v (L x) u := by
  induction W using Finset.induction_on with
  | empty =>
    have he := integrate_smul v (show Measurable (fun _ : I → ℝ => (1:ℝ≥0∞)) from
      measurable_const) 0 u
    simpa using he
  | @insert x W hx ih =>
    simp only [Finset.sum_insert hx]
    rw [integrate_add _ (hl x),ih]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact
