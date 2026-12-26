module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Mask.Rest

/-! Individual endpoints and phase averages enter one stopping test.
The drift in each change is controlled by the marked replies times the
unmarked smallness, positive/single.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open Matrix Finset Schatten Endpoint

variable {V : Type} [Fintype V] [DecidableEq V] {K m N : ℕ}
  {site : Fin K → V} {step : V × Fin m ≃ Fin K} {start : V → Fin m → ℕ}
  {F : Flow V K} {γ : Fin K → ℝ} {δ₁ : Fin K → V → ℝ} {δ₂ : Fin K → V → V → ℝ}
  {l : ℝ} {s : V → ℕ}

/-- Marked pair change at a fixed system of endpoints. -/
def changeTwo (F : Flow V K) (s : V → ℕ) (I : V → Prop) : ℝ :=
  norm 4 (keep (fun _ y => I y) (F.frozenTwo s - Matrix.of (F.two 0)))

/-- Marked triple change at the same endpoints. -/
def changeThree (F : Flow V K) (s : V → ℕ) (I : V → Prop) : ℝ :=
  norm 2 (keep (fun x _ => I x) (F.frozenThree s - initThree F))

/-- Pair change without the initial triple innovation. -/
def changeRest (F : Flow V K) (γ : Fin K → ℝ) (site : Fin K → V)
    (s : V → ℕ) (I : V → Prop) : ℝ :=
  norm 2 (keep (fun _ y => I y) (F.frozenTwo s - (F.still γ site).frozenTwo s))

/-- Phase averages and the two individual changes needed for the current test. -/
def changes (F : Flow V K) (γ : Fin K → ℝ) (site : Fin K → V) (start : V → Fin m → ℕ)
    (s : V → ℕ) (I : V → Prop) : ℝ :=
  gapTwo F start I + gapThree F start I + gapRest F γ site start I +
    changeTwo F s I + changeThree F s I

theorem changes_nonneg (F : Flow V K) (γ : Fin K → ℝ) (site : Fin K → V)
    (start : V → Fin m → ℕ) (s : V → ℕ) (I : V → Prop) :
    0 ≤ changes F γ site start s I :=
  add_nonneg (add_nonneg (add_nonneg (add_nonneg (root_nonneg _) (root_nonneg _))
    (root_nonneg _)) (norm_nonneg 4 _)) (norm_nonneg 2 _)

theorem changes_le {b : ℝ} {I : V → Prop} (h : changes F γ site start s I ≤ b) :
    gapTwo F start I ≤ b ∧ gapThree F start I ≤ b ∧ gapRest F γ site start I ≤ b ∧
      changeTwo F s I ≤ b ∧ changeThree F s I ≤ b := by
  have h₂ : 0 ≤ gapTwo F start I := root_nonneg _
  have h₃ : 0 ≤ gapThree F start I := root_nonneg _
  have hr : 0 ≤ gapRest F γ site start I := root_nonneg _
  have h₂' : 0 ≤ changeTwo F s I := norm_nonneg 4 _
  have h₃' : 0 ≤ changeThree F s I := norm_nonneg 2 _
  unfold changes at h
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

/-- Uniform unmarked control of both matrices of replies. -/
structure Short (F : Flow V K) (s : V → ℕ) (a : ℝ) : Prop where
  first : norm 4 (F.rowOne s) ≤ a
  second : norm 4 (F.rowTwo s) ≤ a

variable {a : ℝ}

theorem Short.two (h : Short F s a) (I : V → Prop) :
    changeTwo F s I ≤ norm 4 (keep (fun _ y => I y) (F.noiseTwo s)) +
      a * norm 4 (keep (fun _ x => I x) (F.rowOne s)) := by
  rw [changeTwo,F.frozenTwo_eq,show Matrix.of (F.two 0) + F.noiseTwo s -
      (F.rowOne s)ᵀ * F.rowOne s - Matrix.of (F.two 0) =
      F.noiseTwo s - (F.rowOne s)ᵀ * F.rowOne s by abel, keep_sub]
  refine (Schatten.norm_sub_le (by norm_num) _ _).trans (add_le_add le_rfl ?_)
  exact (norm_four_le_two _).trans ((drift_two_le F s I).trans
    (mul_le_mul_of_nonneg_right h.first (norm_nonneg 4 _)))

theorem Short.three (h : Short F s a) (ha : a ≤ 1) (I : V → Prop) :
    changeThree F s I ≤ norm 2 (keep (fun x _ => I x) (F.noiseThree s)) +
      3 * (a * norm 4 (keep (fun _ x => I x) (F.rowOne s))) +
      2 * (a * norm 4 (keep (fun _ c => I c.1) (F.rowTwo s))) := by
  have h₁ := mul_le_mul_of_nonneg_left h.second (norm_nonneg 4
    (keep (fun _ x => I x) (F.rowOne s)))
  have h₂ := mul_le_mul_of_nonneg_right h.first (norm_nonneg 4
    (keep (fun _ c => I c.1) (F.rowTwo s)))
  have h₃ : norm 4 (F.rowOne s) ^ 2 ≤ a :=
    by rw [sq]; exact (mul_le_of_le_one_right (norm_nonneg 4 _) (h.first.trans ha)).trans h.first
  have h₄ := mul_le_mul_of_nonneg_left h₃ (norm_nonneg 4
    (keep (fun _ x => I x) (F.rowOne s)))
  exact (three_sub_le F s I).trans (by linarith)

theorem Short.rest (h : Short F s a) (γ : Fin K → ℝ) (site : Fin K → V) (I : V → Prop) :
    changeRest F γ site s I ≤ norm 2 (∑ k, F.θ k •
      keep (fun _ y => I y) (coefRest F γ site s k)) +
      a * norm 4 (keep (fun _ x => I x) (F.rowOne s)) := by
  rw [changeRest,frozen_sub_still,keep_sub,keep_sum]
  simp only [keep_smul]
  exact (Schatten.norm_sub_le (by norm_num) _ _).trans (add_le_add le_rfl
    ((drift_two_le F s I).trans (mul_le_mul_of_nonneg_right h.first (norm_nonneg 4 _))))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end
