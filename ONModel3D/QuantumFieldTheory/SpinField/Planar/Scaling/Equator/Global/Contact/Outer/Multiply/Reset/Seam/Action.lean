module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Reset.Seam.Law

/-! Both reference actions on the one-sided redraw are weighted averages
of the same label-conditioned exterior amplitudes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Reset.Seam

open Finset Matrix Redraw

private theorem sqrt_cond_mul_sqrt_row {L K E : Type} [Fintype L] [Fintype E]
    {p : Matrix (L × K) E ℝ} (hp : ∀ w e, 0 ≤ p w e) (x : L) (z : K) :
    Real.sqrt (Clamp.conditional p z x) * Real.sqrt (Clamp.row p (x,z)) =
      Real.sqrt (Clamp.weight p z) * Clamp.conditional p z x := by
  rw [← Clamp.weight_mul_conditional hp z x,Real.sqrt_mul (Clamp.weight_nonneg hp z)]
  calc
    _ = Real.sqrt (Clamp.weight p z) * (Real.sqrt (Clamp.conditional p z x) * Real.sqrt (Clamp.conditional p z x)) := by ring
    _ = _ := by rw [Real.mul_self_sqrt (Clamp.conditional_nonneg hp z x)]

private theorem project_weighted {L K E : Type} [Fintype L] [Fintype K] [Fintype E] [DecidableEq K]
    {p : Matrix (L × K) E ℝ} (hp : ∀ w e, 0 ≤ p w e) (g : L × K → ℝ) (w : L × K) :
    (project p *ᵥ (fun v => ((Real.sqrt (Clamp.row p v) * g v : ℝ) : ℂ))) w =
      ((Real.sqrt (Clamp.row p w) * ∑ y, Clamp.conditional p w.2 y * g (y,w.2) : ℝ) : ℂ) := by
  rcases w with ⟨x,z⟩
  have hh (y : L) : Real.sqrt (Clamp.conditional p z x) * Real.sqrt (Clamp.conditional p z y) *
      (Real.sqrt (Clamp.row p (y,z)) * g (y,z)) = Real.sqrt (Clamp.row p (x,z)) * (Clamp.conditional p z y * g (y,z)) := by
    calc
      _ = Real.sqrt (Clamp.conditional p z x) *
          (Real.sqrt (Clamp.conditional p z y) * Real.sqrt (Clamp.row p (y,z))) * g (y,z) := by ring
      _ = (Real.sqrt (Clamp.conditional p z x) * Real.sqrt (Clamp.weight p z)) *
          (Clamp.conditional p z y * g (y,z)) := by
        rw [sqrt_cond_mul_sqrt_row hp y z]
        ring
      _ = _ := by rw [mul_comm (Real.sqrt (Clamp.conditional p z x)),← Real.sqrt_mul (Clamp.weight_nonneg hp z),
        Clamp.weight_mul_conditional hp z x]
  simp only [Matrix.mulVec_apply_eq_sum,Fintype.sum_prod_type,project,controlled_apply,realOuter,Matrix.of_apply,
    ite_mul,zero_mul]
  rw [Complex.ofReal_mul,Complex.ofReal_sum,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_eq_single z]
  · simp only [ite_true,← Complex.ofReal_mul,hh]
  · intro z' _ h
    simp [Ne.symm h]
  · simp

private theorem sum_label_weight {L I : Type} [Fintype L] [Fintype I] [DecidableEq I]
    (w : L → ℝ) (a : L → I) (g : I → ℝ) :
    (∑ x, w x * g (a x)) = ∑ i, Clamp.mass w a i * g i := by
  rw [← sum_fiberwise univ a (fun x => w x * g (a x))]
  refine sum_congr rfl fun i _ => ?_
  rw [Clamp.mass,← sum_filter,sum_mul]
  exact sum_congr rfl fun x hx => by rw [mem_fiber.mp hx]

variable {X S Z R I : Type} [Fintype X] [Fintype S] [Fintype Z] [Fintype R]
    [DecidableEq S] [DecidableEq Z] [DecidableEq I] [Fintype I]
    {p : Table X S Z R}

omit [DecidableEq S] in
theorem large_action (hp : ∀ w r, 0 ≤ p w r) (a : (X × S) × Z → I) (r : R) (w : (X × S) × Z) :
    (large p *ᵥ (fun v => (redrawAmplitude p a v r : ℂ))) w =
      (Real.sqrt (Clamp.row p w) * ∑ i, labelLarge p a w.2 i * Real.sqrt (exteriorGiven p a i w.2 r) : ℝ) := by
  simp only [large,redrawAmplitude]
  rw [project_weighted hp]
  exact congrArg (fun t : ℝ => ((Real.sqrt (Clamp.row p w) * t : ℝ) : ℂ))
    (sum_label_weight (fun x : X × S => Clamp.conditional p w.2 x) (fun x => a (x,w.2))
      (fun i => Real.sqrt (exteriorGiven p a i w.2 r)))

theorem small_action (hp : ∀ w r, 0 ≤ p w r) (a : (X × S) × Z → I) (r : R) (w : (X × S) × Z) :
    (small p *ᵥ (fun v => (redrawAmplitude p a v r : ℂ))) w =
      (Real.sqrt (Clamp.row p w) * ∑ i, labelSmall p a w.1.2 w.2 i * Real.sqrt (exteriorGiven p a i w.2 r) : ℝ) := by
  let e := Equiv.prodAssoc X S Z
  let P := augment p
  let F (v : X × (S × Z)) := Real.sqrt (exteriorGiven p a (liftLabel a v) v.2.2 r)
  change ((project P).submatrix e e *ᵥ (fun v => (redrawAmplitude p a v r : ℂ))) w = _
  rw [submatrix_mulVec_equiv]
  change (project P *ᵥ (fun v => ((Real.sqrt (Clamp.row P v) * F v : ℝ) : ℂ))) (e w) = _
  have hP (w : X × (S × Z)) (r : R) : 0 ≤ P w r := hp ((w.1,w.2.1),w.2.2) r
  rw [project_weighted (p := P) hP F (e w)]
  change (((Real.sqrt (Clamp.row p w) * ∑ x, Clamp.conditional P (w.1.2,w.2) x *
      Real.sqrt (exteriorGiven p a (a ((x,w.1.2),w.2)) w.2 r)) : ℝ) : ℂ) = _
  exact congrArg (fun t : ℝ => ((Real.sqrt (Clamp.row p w) * t : ℝ) : ℂ))
    (sum_label_weight (fun x : X => Clamp.conditional P (w.1.2,w.2) x) (fun x => a ((x,w.1.2),w.2))
      (fun i => Real.sqrt (exteriorGiven p a i w.2 r)))

theorem diff_action (hp : ∀ w r, 0 ≤ p w r) (a : (X × S) × Z → I) (r : R) (w : (X × S) × Z) :
    ((small p - large p) *ᵥ (fun v => (redrawAmplitude p a v r : ℂ))) w =
      (Real.sqrt (Clamp.row p w) * ∑ i, delta p a w.1.2 w.2 i * Real.sqrt (exteriorGiven p a i w.2 r) : ℝ) := by
  rw [Matrix.sub_mulVec,Pi.sub_apply,small_action hp,large_action hp,← Complex.ofReal_sub,
    ← mul_sub,← sum_sub_distrib]
  simp only [delta,sub_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Reset.Seam
end
