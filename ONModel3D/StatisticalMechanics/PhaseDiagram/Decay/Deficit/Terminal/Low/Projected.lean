module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Low.Jensen
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Low.Size
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Zero.Bound

/-! Replacing readings by their past conditional versions at every time of a
segment, before taking powers or square sums. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset MeasureTheory Report Deficit.Subspace

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {K l b : ℕ} {D : Finset Site} {P : Protocol ↥D K} {p : ℤ} {ξ : Record K}
  {G : Record K → SpinConfiguration N → ℝ} {R k n : ℕ}

/-- The constant test is admissible on the same segment. -/
theorem screened_one (h : Screened P (signal i j D) (past N p) b G) :
    Screened P (signal i j D) (past N p) b (fun _ _ => 1) :=
  ⟨weight_of_indicator (fun _ => measurable_const) (fun _ _ => Or.inr rfl),h.signal,
    h.stop,h.behind,fun _ => measurable_const,fun _ => known_const _⟩

def drawn (ν : ProbabilityMeasure (SpinConfiguration N)) (p : ℤ)
    (F : SpinConfiguration N → ℝ) (σ : SpinConfiguration N) : ℝ :=
  ∫ τ, F τ ∂draw ν p σ

theorem drawn_tame {F : SpinConfiguration N → ℝ} (h : Tame F) : Tame (drawn ν p F) :=
  (draw_past _ _).tame h

theorem passing_past (h : Screened P (signal i j D) (past N p) b G) (hl : l ≤ b)
    {F : SpinConfiguration N → ℝ} (hF : Tame F) :
    passing P (signal i j D) ν.toMeasure l ξ G F =
      passing P (signal i j D) ν.toMeasure l ξ G (drawn ν p F) :=
  Screen.cond_past h.signal (draw_past _ _) hl h.stop h.behind h.past h.toWeight.tame_test
    (H := fun _ => F) (fun _ => hF) h.known (known_const _)

/-- The dominating nonnegative variable for a posterior square sum. -/
def expense {I : Type} (ν : ProbabilityMeasure (SpinConfiguration N)) (p : ℤ) (n : ℕ)
    (X : Finset I) (F : I → SpinConfiguration N → ℝ) (σ : SpinConfiguration N) : ℝ :=
  (∑ i ∈ X, drawn ν p (F i) σ ^ 2)^n

theorem expense_nonneg {I : Type} {X : Finset I} {F : I → SpinConfiguration N → ℝ}
    (σ : SpinConfiguration N) : 0 ≤ expense ν p n X F σ :=
  pow_nonneg (sum_nonneg fun _ _ => sq_nonneg _) _

theorem expense_tame {I : Type} {X : Finset I} {F : I → SpinConfiguration N → ℝ}
    (hF : ∀ i, Tame (F i)) : Tame (expense ν p n X F) :=
  Screen.tame_pow (Screen.tame_sum X fun i _ => Screen.tame_pow (drawn_tame (hF i)) 2) n

theorem expense_le {I : Type} {G : Record K → SpinConfiguration N → ℝ}
    (h : Screened P (signal i j D) (past N p) b G) (hl : l ≤ b)
    (X : Finset I) (F : I → SpinConfiguration N → ℝ) (hF : ∀ i, Tame (F i)) (n : ℕ) :
    Real.sqrt (∑ a ∈ X, passing P (signal i j D) ν.toMeasure l ξ G (F a) ^ 2) ^ (2*n) ≤
      after P (signal i j D) ν.toMeasure l ξ (expense ν p n X F) := by
  have he (a) := passing_past (ξ := ξ) (ν := ν) h hl (hF a)
  simp_rw [he]
  exact after_table (h.signal.regular _) h.toWeight X (fun a => drawn ν p (F a))
    (fun a => drawn_tame (hF a)) n

theorem after_expense (h : Screened P (signal i j D) (past N p) b G) (hl : l ≤ b)
    {I : Type} (X : Finset I) (F : I → SpinConfiguration N → ℝ) (hF : ∀ i, Tame (F i)) (n : ℕ) :
    Real.sqrt (∑ a ∈ X, after P (signal i j D) ν.toMeasure l ξ (F a) ^ 2) ^ (2*n) ≤
      after P (signal i j D) ν.toMeasure l ξ (expense ν p n X F) := by
  simpa only [passing,after,one_mul] using
    expense_le (ξ := ξ) (ν := ν) (screened_one h) hl X F hF n

theorem tame_appell (x : Fin k → Site) : Tame (appellAt i j ν R x) :=
  tame (continuous_bound (Mirror.appell_continuous _))


theorem drawn_forecast (x : Fin k → Site) :
    (∫ σ, |drawn ν p (appellAt i j ν R x) σ| ^ n ∂ν.toMeasure) ^ (1/(n:ℝ)) =
      forecast i j ν R n p x := by
  unfold forecast
  refine congrArg (· ^ (1/(n:ℝ))) (integral_congr_ae ?_)
  filter_upwards [predict_draw ν p (bounded (tame_appell (i := i) (j := j) (R := R) x))]
    with σ hσ
  rw [appellPast,hσ]
  rfl

theorem integral_expense (hn : 1 ≤ n) (S : Fin k → Finset Site) :
    (∫ σ, expense ν p n (Fintype.piFinset S) (appellAt i j ν R) σ ∂ν.toMeasure) ≤
      rect S (forecast i j ν R (2*n) p) ^ (2*n) := by
  let X := Fintype.piFinset S
  let F (x : Fin k → Site) := drawn ν p (appellAt i j ν R x)
  have h₁ := square_moment_le (μ := ν.toMeasure) (X := F) (s := X) (by omega : 2 ≤ 2*n)
    (fun a _ => (drawn_tame (tame_appell a)).memLp _)
  have he (σ : SpinConfiguration N) :
      Real.sqrt (∑ i ∈ X, F i σ^2) ^ (2*n) =
        expense ν p n X (appellAt i j ν R) σ := by
    rw [pow_mul,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
    rfl
  simp_rw [he] at h₁
  unfold F at h₁
  simp_rw [drawn_forecast] at h₁
  have h₂ := pow_le_pow_left₀
    (Real.rpow_nonneg (integral_nonneg fun _ => expense_nonneg _) _) h₁ (2*n)
  rw [← Real.rpow_mul_natCast (integral_nonneg fun _ => expense_nonneg _),
    one_div_mul_cancel (by positivity : ((2*n:ℕ):ℝ) ≠ 0),Real.rpow_one] at h₂
  exact h₂


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
