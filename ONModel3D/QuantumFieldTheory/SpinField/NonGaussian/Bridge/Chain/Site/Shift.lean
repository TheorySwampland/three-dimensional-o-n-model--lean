module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Expand

/-! Removing one leg multiplies the series by the amplitude of that leg. Through a further path operator the readings with one and two legs at a site reduce to readings with no prescribed leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site

open MeasureTheory Signed
open scoped ENNReal
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Graph I E)
  {a ψ b : I → ℝ} {f f' : Count → ℝ}

theorem total_add {h p : ℝ} (hf : Fine h p f) (hf' : Fine h p f') :
    total h p (fun t => f t + f' t) = total h p f + total h p f' := by
  rw [total,total,total,← hf.tsum_add hf']
  exact tsum_congr fun t => by push_cast; ring

theorem total_mul (h p c : ℝ) (f : Count → ℝ) :
    total h p (fun t => c * f t) = c * total h p f := by
  rw [total,total,← tsum_mul_left]
  exact tsum_congr fun t => by push_cast; ring

private theorem fact (n : ℕ) (z : ℂ) : z^(n+1)/((n+1).factorial:ℂ) * ((n+1:ℕ):ℂ) =
    z * (z^n/(n.factorial:ℂ)) := by
  have h₁ : ((n+1:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.succ_ne_zero
  have h₂ : (n.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [Nat.factorial_succ,Nat.cast_mul,pow_succ']
  field_simp

/-- Remove one positive single leg. -/
theorem total_single (h p : ℝ) (f : Count → ℝ) :
    total h p (fun t => t.1 * f (t.1-1,t.2)) = -Complex.I*h * total h p f := by
  let e (t : Count) : Count := (t.1+1,t.2)
  have he : Function.Injective e := fun s t hs => by
    simp only [e,Prod.mk.injEq,Nat.add_right_cancel_iff] at hs
    exact Prod.ext hs.1 hs.2
  rw [total,total,← he.tsum_eq (f := fun t => coef h p t * ((t.1 * f (t.1-1,t.2) : ℝ) : ℂ)),
    ← tsum_mul_left]
  · refine tsum_congr fun t => ?_
    have hh := fact t.1 (-Complex.I*h)
    simp only [e,coef,Nat.add_sub_cancel]
    push_cast at hh ⊢
    linear_combination ((-Complex.I*p)^t.2.1/t.2.1.factorial * (1/t.2.2.factorial)) * f t * hh
  · intro t ht
    rcases t with ⟨n,s⟩
    cases n with
    | zero => simp at ht
    | succ n => exact ⟨(n,s),rfl⟩

/-- Remove one negative single leg. -/
theorem total_negative (h p : ℝ) (f : Count → ℝ) :
    total h p (fun t => t.2.1 * f (t.1,t.2.1-1,t.2.2)) = -Complex.I*p * total h p f := by
  let e (t : Count) : Count := (t.1,t.2.1+1,t.2.2)
  have he : Function.Injective e := fun s t hs => by
    simp only [e,Prod.mk.injEq,Nat.add_right_cancel_iff] at hs
    exact Prod.ext hs.1 (Prod.ext hs.2.1 hs.2.2)
  rw [total,total,← he.tsum_eq (f := fun t => coef h p t *
      ((t.2.1 * f (t.1,t.2.1-1,t.2.2) : ℝ) : ℂ)),← tsum_mul_left]
  · refine tsum_congr fun t => ?_
    have hh := fact t.2.1 (-Complex.I*p)
    simp only [e,coef,Nat.add_sub_cancel]
    push_cast at hh ⊢
    linear_combination ((-Complex.I*h)^t.1/t.1.factorial * (1/t.2.2.factorial)) * f t * hh
  · intro t ht
    rcases t with ⟨m,n,s⟩
    cases n with
    | zero => simp at ht
    | succ n => exact ⟨(m,n,s),rfl⟩

/-- Remove one double leg. -/
theorem total_double (h p : ℝ) (f : Count → ℝ) :
    total h p (fun t => t.2.2 * f (t.1,t.2.1,t.2.2-1)) = total h p f := by
  let e (t : Count) : Count := (t.1,t.2.1,t.2.2+1)
  have he : Function.Injective e := fun s t hs => by
    simp only [e,Prod.mk.injEq,Nat.add_right_cancel_iff] at hs
    exact Prod.ext hs.1 (Prod.ext hs.2.1 hs.2.2)
  rw [total,total,← he.tsum_eq (f := fun t => coef h p t *
      ((t.2.2 * f (t.1,t.2.1,t.2.2-1) : ℝ) : ℂ))]
  · refine tsum_congr fun t => ?_
    have hh := fact t.2.2 1
    simp only [e,coef,Nat.add_sub_cancel,one_pow] at hh ⊢
    push_cast at hh ⊢
    linear_combination ((-Complex.I*h)^t.1/t.1.factorial * ((-Complex.I*p)^t.2.1/t.2.1.factorial)) *
      f t * hh
  · intro t ht
    rcases t with ⟨m,n,s⟩
    cases s with
    | zero => simp at ht
    | succ s => exact ⟨(m,n,s),rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site
end
