module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Result
import Mathlib.Algebra.Order.Star.Real

/-! The drifts of the frozen second and third cumulants in square norm, and the two square
functions of the martingale of the second cumulants. slow/triangle.md (3), (4), positive/single.md,
the section on the second and the third order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open Matrix Finset Schatten

variable {V : Type} [Fintype V] [DecidableEq V] {K m : ℕ}
  {F : Flow V K} {step : V × Fin m ≃ Fin K} {start : V → Fin m → ℕ} {γ : Fin K → ℝ}
  {δ₁ : Fin K → V → ℝ} {δ₂ : Fin K → V → V → ℝ} {l : ℝ} {N : ℕ} {s : V → ℕ}

/-- The drift of the second cumulants with one slot restricted. -/
theorem drift_two_le (F : Flow V K) (s : V → ℕ) (P : V → Prop) :
    norm 2 (keep (fun _ y => P y) ((F.rowOne s)ᵀ * F.rowOne s)) ≤
      norm 4 (F.rowOne s) * norm 4 (keep (fun _ x => P x) (F.rowOne s)) := by
  have h1 : keep (fun _ y => P y) ((F.rowOne s)ᵀ * F.rowOne s) =
      (F.rowOne s)ᵀ * keep (fun _ x => P x) (F.rowOne s) := by
    refine Matrix.ext fun x y => ?_
    simp only [keep, of_apply, Matrix.mul_apply, mul_ite, mul_zero]
    split_ifs <;> simp
  rw [h1]
  refine (norm_mul_le (p := 4) (q := 4) (by norm_num) (by norm_num) (by norm_num) _ _).trans ?_
  rw [Schatten.norm_transpose (p := 4) (by norm_num)]

/-- The square norm of a contraction of the first with the second replies, with any restriction. -/
theorem contraction_le (F : Flow V K) (s : V → ℕ) (P : V → Prop) (P' : V × V → Prop) :
    norm 2 (keep (fun x p => P x ∧ P' p) ((F.rowOne s)ᵀ * F.rowTwo s)) ≤
      norm 4 (keep (fun _ x => P x) (F.rowOne s)) * norm 4 (keep (fun _ p => P' p) (F.rowTwo s)) := by
  have h1 : keep (fun x p => P x ∧ P' p) ((F.rowOne s)ᵀ * F.rowTwo s) =
      (keep (fun _ x => P x) (F.rowOne s))ᵀ * keep (fun _ p => P' p) (F.rowTwo s) := by
    refine Matrix.ext fun x p => ?_
    simp only [keep, of_apply, Matrix.mul_apply, transpose_apply]
    by_cases h1 : P x <;> by_cases h2 : P' p <;> simp [h1, h2]
  rw [h1]
  refine (norm_mul_le (p := 4) (q := 4) (by norm_num) (by norm_num) (by norm_num) _ _).trans ?_
  rw [Schatten.norm_transpose (p := 4) (by norm_num)]

/-- The coefficient of the noise of the frozen second cumulants, without the strength. -/
def coefTwo (F : Flow V K) (s : V → ℕ) (k : Fin K) : Matrix V V ℝ :=
  Matrix.of fun x y => F.on s k x * F.on s k y * F.second k x y

/-- The rows of the square function of the second cumulants. -/
def rowsTwo (F : Flow V K) (s : V → ℕ) : Matrix (Fin K × V) V ℝ :=
  Matrix.of fun p y => F.θ p.1 * coefTwo F s p.1 p.2 y

omit [DecidableEq V] in
/-- The sum of the squares of the coefficients. -/
theorem rowsTwo_gram (F : Flow V K) (s : V → ℕ) (P : V → V → Prop) :
    (keep (fun p y => P p.2 y) (rowsTwo F s))ᵀ * keep (fun p y => P p.2 y) (rowsTwo F s) =
      ∑ k, F.θ k^2 • ((keep P (coefTwo F s k))ᵀ * keep P (coefTwo F s k)) := by
  refine Matrix.ext fun x y => ?_
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, transpose_apply, keep, rowsTwo, of_apply, Fintype.sum_prod_type,
    Matrix.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun k _ => sum_congr rfl fun z _ => ?_
  split_ifs <;> ring

/-- The square function of the second cumulants, with any restriction of the two slots, in terms
of the third cumulants at the phases. In the frozen third cumulants the last slot stands against
the observed site and the first slot. -/
theorem rowsTwo_le (h : Observed F step start γ δ₁ δ₂ l N)
    (hs : ∀ x u y, (step (x,u)).val < s y → start x u ≤ start y u) (P : V → V → Prop) :
    norm 4 (keep (fun p y => P p.2 y) (rowsTwo F s)) ≤
      √2 * √(l * phaseMean fun u => keep (fun (q : V × V) y => P q.2 y)
        (Matrix.of fun q y => F.frozenThree (fun x => start x u) q.1 (q.2,y))) +
        √(l / m * (N^2 * moveThree F)) + 2 * norm 2 (keep (fun (p : Fin K × V) y => P p.2 y ∧
          p.1.val < s y ∧ p.1.val < s p.2 ∧ p.1.val < F.τ) (Matrix.of fun p y => δ₂ p.1 p.2 y)) := by
  have h1 := rows_general (Z := V) (C := V) h.sweep.before h.short h.nonneg h.gain h.strength
    (fun k => Matrix.of fun q y => F.three k q.1 q.2 y) s
    (fun p => p.1.val < s p.2 ∧ p.1.val < F.τ) (τ := F.τ)
    (fun _ hp => hp.2) (fun u => Matrix.of fun q y => F.frozenThree (fun x => start x u) q.1 (q.2,y))
    (fun x u z y hc ha => by
      have h2 := hs x u y hc
      have h2' := hs x u z ha.1
      have h3 := h.sweep.before x u
      have h4 : min (min (start x u) (min (start z u) (start y u))) F.τ = start x u := by
        have h5 : (step (x,u)).val < F.τ := ha.2
        omega
      simp only [Flow.frozenThree, of_apply, h4]) P fun k z y => δ₂ k z y
  have e4 : keep (fun (p : Fin K × V) y => P p.2 y ∧ p.1.val < s y ∧ p.1.val < s p.2 ∧
      p.1.val < F.τ) (Matrix.of fun p y => F.θ p.1 * (γ p.1 * F.three p.1.val (step.symm p.1).1
        p.2 y + δ₂ p.1 p.2 y)) = keep (fun p y => P p.2 y) (rowsTwo F s) := by
    refine Matrix.ext fun p y => ?_
    simp only [keep, of_apply, rowsTwo, coefTwo, Flow.on, h.second]
    by_cases h2 : P p.2 y <;> by_cases h3 : p.1.val < s y <;> by_cases h4 : p.1.val < s p.2 <;>
      by_cases h5 : p.1.val < F.τ <;> simp [h2, h3, h4, h5]
  simp only [of_apply] at h1
  rw [e4] at h1
  refine h1.trans (add_le_add (add_le_add le_rfl (le_of_eq ?_)) le_rfl)
  simp only [moveThree, Fintype.sum_prod_type]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end
