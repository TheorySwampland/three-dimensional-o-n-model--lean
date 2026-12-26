module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Distinct.Price
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Endpoint

/-! The common differences commute with the posterior means. Both weights are covered by the same expense. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Distinct

open Finset MeasureTheory Report Deficit.Subspace Table.Partition
open QuantumFieldTheory.SpinField.Critical (spinSymmetric_of_isotropic)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {β A : ℝ} {p : ℤ} {R r b k n l K : ℕ} {D : Finset Site} {P : Protocol ↥D K}
  {G : Record K → SpinConfiguration N → ℝ} {ξ : Record K}

theorem passing_read (h : Setting β ν i j) (hq : Regular (signal i j D) ν.toMeasure)
    (hg : Weight G) (b : ℕ) :
    diff b (fun x : Fin k → Site => passing P (signal i j D) ν.toMeasure l ξ G
      (appellAt i j ν R x)) =
      fun x => passing P (signal i j D) ν.toMeasure l ξ G (reading i j ν R b x) := by
  induction b with
  | zero =>
    rw [diff_zero]
    funext x
    refine congrArg _ (funext fun σ => ?_)
    rw [reading,diff_zero]
  | succ b ih =>
    funext x
    rw [diff_succ,ih]
    have he (σ : SpinConfiguration N) : reading i j ν R (b+1) x σ =
        reading i j ν R b (advance 1 x) σ - reading i j ν R b x σ := by
      rw [reading,diff_succ]
      rfl
    simp only [passing,he,mul_sub]
    exact (P.cond_sub hq
      (fun η => ((hg.tame_test η).mul (tame_reading (Current.signed h.state).1 _ _)).integrable)
      (fun η => ((hg.tame_test η).mul (tame_reading (Current.signed h.state).1 _ _)).integrable)).symm

theorem empty_diff (F : (SpinConfiguration N → ℝ) → ℝ) (b : ℕ) :
    diff (b+1) (fun x : Fin 0 → Site => F (appellAt i j ν R x)) = fun _ => 0 := by
  funext x
  rw [diff_succ,Subsingleton.elim (advance 1 x) x,sub_self]

theorem passing_empty (hq : Regular (signal i j D) ν.toMeasure)
    (hg : Weight G) (d b : ℕ) (S : Finset Site) :
    rect (fun _ => S) (diff b fun x : Fin 0 → Site =>
      passing P (signal i j D) ν.toMeasure l ξ G (appellAt i j ν R x)) ≤
        limit n r d 0 b := by
  rw [rect_size]
  cases b with
  | zero =>
    rw [diff_zero]
    have hg₁ := P.cond_le (k := l) (ξ := ξ) hq
      (fun η => (hg.tame_test η).integrable) hg.le_one
    have hg₀ := P.cond_nonneg (k := l) (ξ := ξ) hq hg.nonneg
    simpa [size,appellAt,appell_eq,removed_empty,passing,abs_of_nonneg hg₀,limit] using hg₁
  | succ b =>
    rw [empty_diff]
    simp only [size,zero_pow (by decide : 2 ≠ 0),sum_const_zero,Real.sqrt_zero,limit]
    positivity

/-- The same rough estimate for ordinary or weighted posterior means,
including the empty table. -/
def Prices (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (A : ℝ) (R r : ℕ) (p : ℤ) (n : ℕ)
    (E : (SpinConfiguration N → ℝ) → ℝ) : Prop :=
  ∀ k ≤ 2*r, ∀ b ≤ r, rect (fun _ => outside A R r p)
    (diff b fun x : Fin k → Site => E (appellAt i j ν R x)) ≤ limit n r (depth A R r) k b

theorem passing_prices (h : Setting β ν i j)
    (hg : Screened P (signal i j D) (past N p) b G) (hl : l ≤ b)
    (hc : ∀ k, 1 ≤ k → k ≤ 2*r → ∀ m ≤ r,
      after P (signal i j D) ν.toMeasure l ξ (price i j ν A R r p k m) ≤
        limit n r (depth A R r) k m ^ 2) :
    Prices i j ν A R r p n (passing P (signal i j D) ν.toMeasure l ξ G) := by
  have hq := hg.signal.regular ν.toMeasure
  intro k hk m hm
  by_cases hk' : 1 ≤ k
  · rw [passing_read h hq hg.toWeight]
    refine le_of_sq_le_sq ?_ (by unfold limit; positivity)
    exact (expense_le (ξ := ξ) (ν := ν) hg hl _ (reading i j ν R m)
      (fun x => tame_reading (Current.signed h.state).1 m x) 1).trans (hc k hk' hk m hm)
  · obtain rfl : k = 0 := by omega
    exact passing_empty hq hg.toWeight _ _ _

theorem after_prices (h : Setting β ν i j)
    (hg : Screened P (signal i j D) (past N p) b G) (hl : l ≤ b)
    (hc : ∀ k, 1 ≤ k → k ≤ 2*r → ∀ m ≤ r,
      after P (signal i j D) ν.toMeasure l ξ (price i j ν A R r p k m) ≤
        limit n r (depth A R r) k m ^ 2) :
    Prices i j ν A R r p n (after P (signal i j D) ν.toMeasure l ξ) := by
  have he : passing P (signal i j D) ν.toMeasure l ξ (fun _ _ => 1) =
      after P (signal i j D) ν.toMeasure l ξ := by
    funext F
    simp only [passing,after,one_mul]
  rw [← he]
  exact passing_prices h (screened_one hg) hl hc

theorem linear_read (h : Setting β ν i j) (x : Fin 1 → Site) :
    appellAt i j ν R x = signalAt i j ν R (x 0) := by
  funext σ
  rw [appellAt,Tensor.appell,corrected_eq,show (univ : Finset (Fin 1)) = {0} by rfl]
  exact Mirror.wick_single (spinSymmetric_of_isotropic h.state.isotropic) x 0 σ

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Distinct
end
