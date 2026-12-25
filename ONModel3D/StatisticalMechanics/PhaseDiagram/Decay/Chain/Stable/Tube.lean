module

public import ONModel3D.StatisticalMechanics.LeeYang.Rayleigh
public import ONModel3D.StatisticalMechanics.LeeYang.Tube
public import ONModel3D.StatisticalMechanics.LeeYang.Taylor
public import ONModel3D.StatisticalMechanics.LeeYang.Euler
public import ONModel3D.StatisticalMechanics.LeeYang.Cone

/-! Zeros of a stable polynomial after finitely many operators `y + c ∂` of first order with
complex coefficients, item 8 of decay-vanish.md, section four. The coefficients `c` lie in the
upper half plane, and each step reads the logarithmic derivative on a line. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open MvPolynomial
open StatisticalMechanics.LeeYang
open scoped ComplexConjugate

variable {ι I : Type*} {N : ℕ+} {a : Fin N}

/-- The value at `z` of the operators `y + c ∂` applied to a real polynomial. -/
def act [Fintype ι] (z : ι → ℂ) : List (ℝ × ℂ × (ι → ℝ)) → MvPolynomial ι ℝ → ℂ
  | [],P => complexEval z P
  | p :: l,P => p.1 * act z l P + p.2.1 * act z l (dir p.2.2 P)

/-- On a line the value is a polynomial, and its derivative is one more operator. -/
theorem exists_line [Fintype ι] (z : ι → ℂ) (e : ι → ℝ) (l : List (ℝ × ℂ × (ι → ℝ)))
    (P : MvPolynomial ι ℝ) : ∃ q : Polynomial ℂ, ∀ t : ℂ, q.eval t = act (along z e t) l P ∧
      q.derivative.eval t = act (along z e t) l (dir e P) := by
  induction l generalizing P with
  | nil => exact ⟨complexLine P z e,fun t => ⟨eval_complexLine _ _ _ _,by
      rw [derivative_complexLine,eval_complexLine]
      rfl⟩⟩
  | cons p l ih =>
    obtain ⟨q,hq⟩ := ih P
    obtain ⟨q',hq'⟩ := ih (dir p.2.2 P)
    refine ⟨Polynomial.C (p.1:ℂ) * q + Polynomial.C p.2.1 * q',fun t => ⟨?_,?_⟩⟩
    · simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,act,(hq t).1,(hq' t).1]
    · simp only [Polynomial.derivative_add,Polynomial.derivative_C_mul,Polynomial.eval_add,
        Polynomial.eval_mul,Polynomial.eval_C,act,(hq t).2,(hq' t).2,dir_comm e]

variable [Fintype I] {P : MvPolynomial (Axis I N) ℝ} {d : ℕ} {l : List (ℝ × ℂ × (Axis I N → ℝ))}

/-- The logarithmic derivative in a direction of the cone. -/
theorem act_line {z : Axis I N → ℂ} {f e : Axis I N → ℝ}
    (h : ∀ (z : Axis I N → ℂ) (f : Axis I N → ℝ), f ∈ future I a → (∀ k, (z k).im = f k) →
      act z l P ≠ 0) (hf : f ∈ future I a) (hz : ∀ k, (z k).im = f k) (he : e ∈ future I a) :
    (act z l (dir e P) / act z l P).im ≤ 0 := by
  obtain ⟨q,hq⟩ := exists_line z e l P
  have h0 : along z e 0 = z := funext fun k => by simp [along]
  have h1 := logDeriv_im_nonpos q (fun s hs => by
    rw [(hq s).1]
    exact h _ _ (future_add hf (future_smul he hs)) fun k => by simp [along,hz k])
    (by rw [(hq 0).1,h0]; exact h z f hf hz)
  rwa [(hq 0).1,(hq 0).2,h0] at h1

theorem act_ne_zero (hP : P.IsHomogeneous d) (hp : ∀ e ∈ future I a, P.HyperbolicAt e)
    (hl : ∀ p ∈ l, 0 < p.1 ∧ 0 < p.2.1.im ∧ p.2.2 ∈ future I a) (z : Axis I N → ℂ)
    (f : Axis I N → ℝ) (hf : f ∈ future I a) (hz : ∀ k, (z k).im = f k) : act z l P ≠ 0 := by
  induction l generalizing z f with
  | nil => exact nonzero_tube hP (hp f hf) z hz
  | cons p l ih =>
    have h1 := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
    obtain ⟨hy,hc,he⟩ := hl p List.mem_cons_self
    have h2 := act_line h1 hf hz he
    have h3 := h1 z f hf hz
    intro h4
    have hc0 : p.2.1 ≠ 0 := fun h => by simp [h] at hc
    have h5 : act z l (dir p.2.2 P) / act z l P = (p.1:ℂ) * -(p.2.1)⁻¹ := by
      rw [act] at h4
      field_simp
      linear_combination h4
    rw [h5,Complex.im_ofReal_mul,Complex.neg_im,Complex.inv_im,neg_div,neg_neg] at h2
    exact absurd h2 (not_le.mpr (mul_pos hy (div_pos hc (Complex.normSq_pos.mpr hc0))))

/-- One more operator on a stable polynomial has a value in a half plane relative to it. -/
theorem act_im (hP : P.IsHomogeneous d) (hp : ∀ e ∈ future I a, P.HyperbolicAt e)
    (hl : ∀ p ∈ l, 0 < p.1 ∧ 0 < p.2.1.im ∧ p.2.2 ∈ future I a) {z : Axis I N → ℂ}
    {f e : Axis I N → ℝ} (hf : f ∈ future I a) (hz : ∀ k, (z k).im = f k) (he : e ∈ future I a) :
    (act z l (dir e P) * conj (act z l P)).im ≤ 0 := by
  have h1 := act_ne_zero hP hp hl
  have h2 := act_line h1 hf hz he
  have h3 := h1 z f hf hz
  have h4 : act z l (dir e P) * conj (act z l P) =
      (Complex.normSq (act z l P) : ℂ) * (act z l (dir e P) / act z l P) := by
    rw [Complex.normSq_eq_conj_mul_self]
    field_simp
  rw [h4,Complex.im_ofReal_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg _) h2

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
