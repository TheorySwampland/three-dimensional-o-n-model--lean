module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Side

/-! Differences along a normal of a reflection positive lattice kernel,
summable/laplacian.md (2), (3). The form of one source is a completely monotone
sequence of the depth, so each difference costs the inverse of the depth. Two
sources are compared by the Cauchy inequality for the differenced form.
 -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open ConstructiveQFT.Model.Ising3D.ScalingLimit (HankelPositive hankelDiff)

variable {K : Site → ℝ} {v : Side} {m n : ℕ} {f g : Site →₀ ℝ}

/-- The difference of order `k`. -/
abbrev diff (k : ℕ) : (ℕ → ℝ) → ℕ → ℝ := hankelDiff^[k]

theorem diff_succ (k : ℕ) (a : ℕ → ℝ) (n : ℕ) :
    diff (k+1) a n = diff k a n - diff k a (n+1) := by
  simp only [diff,Function.iterate_succ_apply',hankelDiff]

theorem diff_combine (k : ℕ) (a b c : ℕ → ℝ) (p q r : ℝ) (n : ℕ) :
    diff k (fun n => p * a n + q * b n + r * c n) n =
      p * diff k a n + q * diff k b n + r * diff k c n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [diff_succ,ih]; ring

/-- Each difference gains the inverse of the depth. -/
theorem diff_decay {a : ℕ → ℝ} (ha : ∀ k n, 0 ≤ diff k a n) (h k n : ℕ) :
    ((h:ℝ)+1)^k * diff k a (n+k*h) ≤ a n := by
  have hm (k n j : ℕ) : diff k a (n+j) ≤ diff k a n := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have := ha (k+1) (n+j)
      rw [diff_succ] at this
      exact (sub_nonneg.mp this).trans ih
  induction k with
  | zero => simp [diff]
  | succ k ih =>
    refine le_trans ?_ ih
    have hs : ∀ j : ℕ, (j:ℝ) * diff (k+1) a (n+k*h+j) ≤
        diff k a (n+k*h) - diff k a (n+k*h+j) := by
      intro j
      induction j with
      | zero => simp
      | succ j hj =>
        have h1 := hm (k+1) (n+k*h+j) 1
        have h2 := diff_succ k a (n+k*h+j)
        have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) j)
        push_cast
        rw [← add_assoc]
        linarith
    have h1 := hs h
    have h2 := diff_succ k a (n+k*h+h)
    have h3 := ha k (n+k*h+h+1)
    rw [show n+(k+1)*h = n+k*h+h by ring,pow_succ,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
