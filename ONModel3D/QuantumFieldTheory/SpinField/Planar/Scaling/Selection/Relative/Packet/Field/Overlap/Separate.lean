module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Report

/-! A finite array can expose an arbitrary injected cell. A score
constant on that cell factors from any test on the cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Overlap

open Reference MeasureTheory Meet.Reading
open UniqueCFT.Report (Law)
open Finset
open scoped Classical

variable {A I J : Type}


private def split (e : J ↪ I) : J ⊕ (↥(Set.range e)ᶜ) ≃ I :=
  (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl fun i => i ∈ Set.range e)

private def separate (e : J ↪ I) :
    (I → A) ≃ (J → A) × (↥(Set.range e)ᶜ → A) :=
  (Equiv.arrowCongr (split e).symm (Equiv.refl A)).trans (Equiv.sumArrowEquivProdArrow ..)

variable [Fintype A] [Nonempty A] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem factor (P : I → Law A) (e : J ↪ I) (f : (I → A) → ℝ) (g : (J → A) → ℝ)
    (hf : ∀ x y, (∀ i ∉ Set.range e, x i = y i) → f x = f y) :
    (Law.array P).mean (fun x => f x * g (x ∘ e)) =
      (Law.array P).mean f * (Law.array (P ∘ e)).mean g := by
  let R := Law.array (fun i : ↥(Set.range e)ᶜ => P i.val)
  let Q := Law.array (P ∘ e)
  let E := separate (A := A) e
  have hp (x : I → A) : (Law.array P).mass x = Q.mass (x ∘ e) * R.mass (fun i => x i.val) := by
    change (∏ i, (P i).mass (x i)) = _
    rw [← Equiv.prod_comp (split e) (fun i => (P i).mass (x i)),Fintype.prod_sum_type]
    rfl
  let u (w : ↥(Set.range e)ᶜ → A) := f (E.symm ((fun _ => Classical.arbitrary A),w))
  have hu (x : I → A) : f x = u (fun i => x i.val) := by
    apply hf
    intro i hi
    exact (congrArg (fun p => p.2 (⟨i,hi⟩ : ↥(Set.range e)ᶜ))
      (E.apply_symm_apply ((fun _ => Classical.arbitrary A),fun i => x i.val))).symm
  have he : (Law.array P).mean f = R.mean u := by
    rw [Law.mean]
    refine (Fintype.sum_equiv E _ (fun y => Q.mass y.1 * (R.mass y.2 * u y.2)) ?_).trans ?_
    · intro x
      rw [hp,hu,mul_assoc]
      rfl
    rw [Fintype.sum_prod_type]
    simp_rw [← mul_sum]
    rw [← sum_mul,Q.total,one_mul]
    rfl
  rw [he,Law.mean]
  refine (Fintype.sum_equiv E _ (fun y => (Q.mass y.1 * g y.1) * (R.mass y.2 * u y.2)) ?_).trans ?_
  · intro x
    rw [hp,hu]
    change _ = Q.mass (x ∘ e) * g (x ∘ e) *
      (R.mass (fun i => x i.val) * u (fun i => x i.val))
    ac_rfl
  rw [Fintype.sum_prod_type]
  simp_rw [← mul_sum]
  rw [← sum_mul,mul_comm]
  rfl

theorem marginal (P : I → Law A) (e : J ↪ I) (g : (J → A) → ℝ) :
    (Law.array P).mean (fun x => g (x ∘ e)) = (Law.array (P ∘ e)).mean g := by
  simpa only [one_mul,Law.mean_const] using factor P e (fun _ => 1) g (fun _ _ _ => rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Overlap
end
