module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Drift
import Mathlib.Algebra.Order.Star.Real

/-! The frozen second and third cumulants of one path, with one slot restricted, are at most
the start, the martingale part and the replies to the drift, when the rows of the first replies are
small. slow/triangle.md (3), positive/single.md, the section on the second and the third order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open Matrix Finset Schatten

variable {V : Type} [Fintype V] [DecidableEq V] {K m : ℕ}

/-- The cumulants do not depend on the order of the slots. -/
structure Flow.Symmetric (F : Flow V K) : Prop where
  two : ∀ k x y, F.two k x y = F.two k y x
  swap : ∀ k x y z, F.three k x y z = F.three k y x z
  last : ∀ k x y z, F.three k x y z = F.three k x z y
  second : ∀ k x y, F.second k x y = F.second k y x

/-- The third cumulants at time zero. -/
def initThree (F : Flow V K) : Matrix V (V × V) ℝ := Matrix.of fun x p => F.three 0 x p.1 p.2

/-- The change of the second cumulants, frozen at the phases, with one slot restricted. -/
def gapTwo (F : Flow V K) (start : V → Fin m → ℕ) (I : V → Prop) : ℝ := root fun u =>
  norm 4 (keep (fun _ y => I y) (F.frozenTwo (fun x => start x u) - Matrix.of (F.two 0)))

/-- The change of the third cumulants, frozen at the phases, with one slot restricted. -/
def gapThree (F : Flow V K) (start : V → Fin m → ℕ) (I : V → Prop) : ℝ := root fun u =>
  norm 2 (keep (fun x _ => I x) (F.frozenThree (fun x => start x u) - initThree F))

/-- The error of the first replies: the change inside the phases and the replies to the drift. -/
def errOne (F : Flow V K) (m : ℕ) (δ₁ : Fin K → V → ℝ) (l : ℝ) (N : ℕ) (I : V → Prop) : ℝ :=
  √(l / m * (N^2 * moveTwo F)) + 2 * norm 2 (keep (fun k x => I x ∧ k.val < F.τ) (Matrix.of δ₁))

/-- The error of the second replies. -/
def errTwo (F : Flow V K) (m : ℕ) (δ₂ : Fin K → V → V → ℝ) (l : ℝ) (N : ℕ) (I : V → Prop) : ℝ :=
  √(l / m * (N^2 * moveThree F)) + 2 * norm 2 (keep (fun (k : Fin K) (c : V × V) => I c.1 ∧
    k.val < F.τ) (Matrix.of fun k c => δ₂ k c.1 c.2))

variable {F : Flow V K} {step : V × Fin m ≃ Fin K} {start : V → Fin m → ℕ} {γ : Fin K → ℝ}
  {δ₁ : Fin K → V → ℝ} {δ₂ : Fin K → V → V → ℝ} {l : ℝ} {N : ℕ} {s : V → ℕ}

omit [Fintype V] [DecidableEq V] in
theorem keep_add {R C : Type} (P : R → C → Prop) (A B : Matrix R C ℝ) :
    keep P (A + B) = keep P A + keep P B := by
  refine Matrix.ext fun x y => ?_
  simp only [keep, of_apply, Matrix.add_apply]
  split_ifs <;> simp

omit [Fintype V] [DecidableEq V] in
theorem keep_neg {R C : Type} (P : R → C → Prop) (A : Matrix R C ℝ) :
    keep P (-A) = -keep P A := by
  refine Matrix.ext fun x y => ?_
  simp only [keep, of_apply, Matrix.neg_apply]
  split_ifs <;> simp

omit [Fintype V] [DecidableEq V] in
theorem keep_sub {R C : Type} (P : R → C → Prop) (A B : Matrix R C ℝ) :
    keep P (A - B) = keep P A - keep P B := by
  rw [sub_eq_add_neg, keep_add, keep_neg, ← sub_eq_add_neg]

theorem errOne_nonneg (I : V → Prop) : 0 ≤ errOne F m δ₁ l N I :=
  add_nonneg (Real.sqrt_nonneg _) (mul_nonneg zero_le_two (norm_nonneg 2 _))

theorem errTwo_nonneg (I : V → Prop) : 0 ≤ errTwo F m δ₂ l N I :=
  add_nonneg (Real.sqrt_nonneg _) (mul_nonneg zero_le_two (norm_nonneg 2 _))

/-- The frozen second cumulants themselves. -/
theorem root_two_le (F : Flow V K) (start : V → Fin m → ℕ) (I : V → Prop) :
    root (fun u => norm 4 (keep (fun _ y => I y) (F.frozenTwo fun x => start x u))) ≤
      gapTwo F start I + norm 4 (keep (fun _ y => I y) (Matrix.of (F.two 0))) := by
  refine root_le (fun u => norm_nonneg 4 _) (norm_nonneg 4 _) fun u => ?_
  have h := Schatten.norm_add_le (p := 4) (by norm_num) (keep (fun _ y => I y)
    (F.frozenTwo (fun x => start x u) - Matrix.of (F.two 0)))
    (keep (fun _ y => I y) (Matrix.of (F.two 0)))
  rwa [← keep_add, sub_add_cancel] at h

/-- The rows of the first replies at the ends of any phase. -/
theorem rowOne_phase (h : Observed F step start γ δ₁ δ₂ l N) (I : V → Prop) (t : Fin m) :
    norm 4 (keep (fun _ x => I x) (F.rowOne fun x => start x t)) ≤ √2 * √l * (gapTwo F start I +
      norm 4 (keep (fun _ y => I y) (Matrix.of (F.two 0)))) + errOne F m δ₁ l N I := by
  have h1 := rowOne_le (s := fun x => start x t) h (fun x u y h1 => h.sweep.order x u y t h1) I
  rw [phaseMean_root h.nonneg, ← mul_assoc] at h1
  have h2 := mul_le_mul_of_nonneg_left (root_two_le F start I)
    (mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg l))
  have h3 : norm 2 (keep (fun (k : Fin K) x => I x ∧ k.val < start x t ∧ k.val < F.τ)
      (Matrix.of δ₁)) ≤ norm 2 (keep (fun (k : Fin K) x => I x ∧ k.val < F.τ) (Matrix.of δ₁)) :=
    norm_two_le fun k x => by
      simp only [keep, of_apply]
      by_cases h4 : I x <;> by_cases h5 : k.val < start x t <;> by_cases h6 : k.val < F.τ <;>
        simp [h4, h5, h6]
  rw [errOne]
  linarith

/-- The change of the second cumulants. -/
theorem gapTwo_le (h : Observed F step start γ δ₁ δ₂ l N) (I : V → Prop) {ε : ℝ} (hε : 0 ≤ ε)
    (hrow : ∀ t, norm 4 (F.rowOne fun x => start x t) ≤ ε) (hs : √2 * √l * ε ≤ 1/2) :
    gapTwo F start I ≤ 2 * root (fun u => norm 4 (keep (fun _ y => I y)
      (F.noiseTwo fun x => start x u))) + 2 * ε * (√2 * √l *
        norm 4 (keep (fun _ y => I y) (Matrix.of (F.two 0))) + errOne F m δ₁ l N I) := by
  set κ := norm 4 (keep (fun _ y => I y) (Matrix.of (F.two 0)))
  have hκ : 0 ≤ κ := norm_nonneg 4 _
  have hl := mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg l)
  have hg : 0 ≤ gapTwo F start I := root_nonneg _
  have he := errOne_nonneg (F := F) (m := m) (δ₁ := δ₁) (l := l) (N := N) I
  have h1 : gapTwo F start I ≤ root (fun u => norm 4 (keep (fun _ y => I y)
      (F.noiseTwo fun x => start x u))) + ε * (√2 * √l * (gapTwo F start I + κ) +
        errOne F m δ₁ l N I) := by
    refine root_le (fun u => norm_nonneg 4 _) (mul_nonneg hε (add_nonneg (mul_nonneg hl
      (add_nonneg hg hκ)) he)) fun u => ?_
    rw [F.frozenTwo_eq, show Matrix.of (F.two 0) + F.noiseTwo (fun x => start x u) -
      (F.rowOne fun x => start x u)ᵀ * (F.rowOne fun x => start x u) - Matrix.of (F.two 0) =
      F.noiseTwo (fun x => start x u) - (F.rowOne fun x => start x u)ᵀ *
        (F.rowOne fun x => start x u) by abel, keep_sub]
    refine (Schatten.norm_sub_le (p := 4) (by norm_num) _ _).trans (add_le_add le_rfl ?_)
    refine (norm_four_le_two _).trans ((drift_two_le F _ I).trans ?_)
    exact mul_le_mul (hrow u) (rowOne_phase h I u) (norm_nonneg 4 _) hε
  nlinarith [mul_le_mul_of_nonneg_right hs hg]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end
