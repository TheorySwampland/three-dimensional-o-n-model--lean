module

public import ONModel3D.StatisticalMechanics.LeeYang.Response
public import ONModel3D.StatisticalMechanics.LeeYang.ExpBound
public import ONModel3D.StatisticalMechanics.LeeYang.ExpIntegral

/-! Pass the finite differential exponential to sphere integrals without
interchanging an uncontrolled order of differentiation and approximation,
continuity/cone-source.md, lines 105–113. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Filter
open scoped Topology

open MvPolynomial MeasureTheory

variable {I : Type*} {N : ℕ+} {a : Fin N} {x v b : Axis I N → ℝ}

variable [Fintype I] {P Q : ℕ → MvPolynomial (Axis I N) ℝ}
    {W V : (I → Spin N) → ℂ} {M B : ℝ}

variable {E : Type*} [Fintype E] {u : E → Axis I N → ℝ} {τ : ℝ}

theorem eval_mixed_evolve (x b : Axis I N → ℝ) (u : E → Axis I N → ℝ)
    (τ : ℝ) (d : ℕ) (l : List (I × Fin N)) (R : MvPolynomial (Axis I N) ℝ) :
    (eval x (mixed l (evolve d none b u 0 τ R)) : ℂ) =
      ∑ n ∈ Finset.range (d+1), ((τ^n / n.factorial : ℝ) : ℂ) *
        (eval x (mixed l ((step none b u 0)^[n] R)) : ℂ) := by
  simp only [evolve,mixed_sum,mixed_C_mul,map_sum,map_mul,eval_C,
    Complex.ofReal_sum,Complex.ofReal_mul]

theorem Reads.evolve (h : Reads a x P W M) (hx : x none = 1)
    (hb : b none = 0) (hu : ∀ i, u i none = 0) (hτ : 0 ≤ τ)
    {d : ℕ → ℕ} (hd : Tendsto d atTop atTop) :
    Reads a x (fun m => LeeYang.evolve (d m) none b u 0 τ (P m))
      (fun σ => Complex.exp ((τ:ℂ) * gain a b u σ) * W σ)
      (M * Real.exp (τ * expense b u)) := by
  have hc := continuous_gain a b u
  refine ⟨(hc.const_mul (τ:ℂ)).cexp.mul h.1,
    mul_nonneg h.2.1 (Real.exp_pos _).le,fun l => ?_⟩
  let f (n m : ℕ) := (eval x (mixed l ((LeeYang.step none b u 0)^[n] (P m))) : ℂ)
  let g (n : ℕ) := ∫ σ, (gain a b u σ)^n * (marks a l σ * W σ) ∂prior I N
  have hf (n m) : ‖f n m‖ ≤ M * (expense b u)^n := ((h.iterate hx hb hu n).2.2 l).1 m
  have ht (n) : Tendsto (f n) atTop (𝓝 (g n)) := by
    have he (σ : I → Spin N) : gain a b u σ ^ n * (marks a l σ * W σ) =
        marks a l σ * (gain a b u σ ^ n * W σ) := mul_left_comm _ _ _
    simp only [g,he]
    exact ((h.iterate hx hb hu n).2.2 l).2
  simp only [eval_mixed_evolve]
  refine ⟨fun m => norm_exp_sum_le h.2.1 (expense_nonneg b u) hτ hf m (d m),?_⟩
  have hi := tendsto_exp_sum h.2.1 (expense_nonneg b u) hτ hf ht hd
  have hw : Continuous (fun σ => marks a l σ * W σ) := (continuous_marks a l).mul h.1
  unfold g at hi
  rw [tsum_exp_integral (prior I N) hw hc τ] at hi
  have he (σ : I → Spin N) : Complex.exp ((τ:ℂ) * gain a b u σ) * (marks a l σ * W σ) =
      marks a l σ * (Complex.exp ((τ:ℂ) * gain a b u σ) * W σ) := mul_left_comm _ _ _
  simp only [he] at hi
  exact hi

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
