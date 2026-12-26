module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Thin.Price

/-! Descending in the cancellation order, with a second induction doubling the radius of the row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Thin

open Finset MeasureTheory Cumulant
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {p a : ℤ} {x z o : Site} {q t k l d n w R s : ℕ} {β ρ b B m : ℝ}
  {Z F : SpinConfiguration N → ℝ} {H : Site → Site → ℝ} {γ : Site → ℝ}

open Table.Smooth (box)
variable {A : ℝ} {f : Site → ℝ}

def LocalBound (f : Site → ℝ) (w : ℕ) (B : ℝ) := ∀ s, 8*s ≤ w → ∀ z ∈ box s, |f z| ≤ B

theorem decrease (ha : 0 ≤ A) (hb : 0 ≤ B) (ht : t < l) (hf : LocalBound f w B)
    (he : Estimate f w (l+1) t (A*B)) : Estimate f w l t (raise t A * B) := by
  have claim (u : ℕ) : ∀ s, w-s ≤ u → 1 ≤ s → 8*s ≤ w → ∀ m γ, Source.Cancels s l m γ →
      |action s γ f| ≤ m * (raise t A * B) * ((s:ℝ)/w)^t := by
    induction u with
    | zero => intro s h hs hw; omega
    | succ u ih =>
      intro s h hs hw m γ hc
      have hm : 0 ≤ m := (sum_nonneg fun _ _ => abs_nonneg _).trans hc.mass
      by_cases h₀ : 8*(2*s) ≤ w
      · have h₁ := ih (2*s) (by omega) (by omega) h₀ m _ (cancels_twice hc)
        have h₂ := he (2*s) (by omega) h₀ _ _ (cancels_step hc)
        rw [action_step] at h₂
        have h₃ := abs_sub_le (action s γ f) (((2:ℝ)^l)⁻¹ * action (2*s) (push s γ twice) f) 0
        rw [sub_zero,sub_zero] at h₃
        refine h₃.trans ?_
        rw [abs_mul,abs_of_pos (by positivity : 0 < ((2:ℝ)^l)⁻¹)]
        exact (add_le_add h₂ (mul_le_mul_of_nonneg_left h₁ (by positivity))).trans
          (price ha hb hm ht)
      refine (action_le hc hb (hf s hw)).trans ?_
      refine (le_mul_of_one_le_right (mul_nonneg hm hb)
        (base (t := t) ha (by omega : 1 ≤ w) (by omega : w ≤ 16*s))).trans_eq ?_
      ring
  exact fun s => claim w s (by omega)

/-- Cost of an arbitrary number of order reductions. -/
def billAt (t : ℕ) (A : ℝ) : ℕ → ℝ
  | 0 => A
  | u+1 => raise t (billAt t A u)

theorem billAt_pos (ha : 0 < A) (t u : ℕ) : 0 < billAt t A u := by
  induction u with
  | zero => exact ha
  | succ u ih => exact raise_pos ih.le t

theorem descend (ha : 0 < A) (hb : 0 ≤ B) (hf : LocalBound f w B) (ht : t < l)
    (he : Estimate f w (l+n) t (A*B)) :
    Estimate f w l t (billAt t A n * B) := by
  induction n generalizing l with
  | zero => exact he
  | succ n ih =>
    rw [show l + (n+1) = (l+1)+n by omega] at he
    exact decrease (billAt_pos ha t n).le hb ht hf (ih (by omega : t < l+1) he)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Thin
end
