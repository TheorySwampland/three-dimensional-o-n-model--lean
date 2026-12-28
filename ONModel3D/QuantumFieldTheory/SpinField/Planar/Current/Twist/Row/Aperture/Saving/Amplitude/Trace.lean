module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude.Move

/-! Keep the actual lists of vertices read, including repeated
visits. A second prefix only weakens the table on its own list.
The first prefix can then use the product table without loss on
the event that those two lists are disjoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude

open NonGaussian Bridge Bridge.Chain MeasureTheory
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Bridge.Graph I E) {p q r s : I → ℝ} {F G : Reading I} {u v : List I}
variable {D : I → Prop} {x : I} {a : I × I}

omit [Fintype I] [DecidableEq I] in
theorem unmet_append {j : List I} : Unmet (u++v) j ↔ Unmet u j ∧ Unmet v j := by
  simp only [Unmet,List.forall_mem_append]

omit [Fintype I] in
private theorem integrate_zero (u : List I) (p : I → ℝ) : integrate u 0 p = 0 := by
  induction u generalizing p with
  | nil => rfl
  | cons i u ih => simp [integrate,primitive,ih]

theorem move_zero (u : List I) (p : I → ℝ) : move g u 0 p = 0 := by
  rw [move,mul_zero,integrate_zero,ENNReal.zero_div]

theorem step_zero (D : I → Prop) (x : I) (p : I → ℝ) :
    step g D x p (fun _ => 0) = 0 := by
  simp [step,move_zero]

theorem step_on {f h : Flight I → Reading I} (hp : 0 ≤ p)
    (h₀ : ∀ e, First D x e → ∀ r, After e.1 p r → f e r ≤ h e r) :
    step g D x p f ≤ step g D x p h := by
  refine tsum_le_tsum fun e => ?_
  split
  · rename_i he
    exact mul_le_mul_right (move_mono g hp (h₀ e he)) _
  exact le_rfl

theorem traced_le {f : I × I → List I → (I → ℝ) → Reading I}
    {h : I × I → (I → ℝ) → Reading I} (hp : 0 ≤ p)
    (h₀ : ∀ z (i : List I) r s, (∀ x ∈ i, D x) → After i p s → f z i r s ≤ h z r s) :
    traced g D a p f ≤ two g D a p h := by
  refine step_on g hp fun e he r hr => step_on g hr.nonneg fun d hd s hs =>
    h₀ (e.2,d.2) (e.1++d.1) r s ?_ (hr.append hs)
  exact List.forall_mem_append.mpr ⟨he.2.1,hd.2.1⟩

theorem step_product {f h : Flight I → Reading I} (hp : 0 ≤ p) (hq : After v 1 q)
    (hz : ∀ e, ¬ Unmet e.1 v → f e = 0)
    (ht : ∀ e, Unmet e.1 v → ∀ r, After e.1 p r → f e r ≤ h e (r*q)) :
    step g D x p f ≤ step g D x (p*q) h := by
  rw [mul_comm p q]
  refine tsum_le_tsum fun e => ?_
  split
  · by_cases he : Unmet e.1 v
    · refine mul_le_mul_right (move_on g hp hq.nonneg hq.le
        (fun i hi => hq.off i (he i hi)) fun r hr => ?_) _
      rw [mul_comm q r]
      exact ht e he r hr
    · rw [hz e he,move_zero,mul_zero]
      exact bot_le
  exact le_rfl

theorem traced_product {f : I × I → List I → (I → ℝ) → Reading I}
    {h : I × I → (I → ℝ) → Reading I} (hp : 0 ≤ p) (hq : After v 1 q)
    (hz : ∀ z i r s, ¬ Unmet i v → f z i r s = 0)
    (ht : ∀ z i r s, Unmet i v → After i p s → f z i r s ≤ h z (r*q) (s*q)) :
    traced g D a p f ≤ two g D a (p*q) h := by
  refine step_product g hp hq ?_ fun e he r hr =>
    step_product g hr.nonneg hq ?_ fun d hd s hs =>
      ht (e.2,d.2) (e.1++d.1) r s (unmet_append.mpr ⟨he,hd⟩) (hr.append hs)
  · intro e he
    funext r
    have h₀ : (fun (d : Flight I) s => f (e.2,d.2) (e.1++d.1) r s) =
        (fun _ => 0) := by
      funext d s
      exact hz _ _ _ _ (fun hu => he (unmet_append.mp hu).1)
    rw [h₀,step_zero]
    rfl
  · intro d hd
    funext s
    exact hz _ _ _ _ (fun hu => hd (unmet_append.mp hu).2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude
end
