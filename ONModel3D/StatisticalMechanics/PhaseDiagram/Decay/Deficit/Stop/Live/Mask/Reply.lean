module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Mask.Time
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Small

/-! First and second replies on active slots. The estimates can read the
frozen tables one step before the stop, including at an individual endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open Matrix Finset Schatten Endpoint

variable {V : Type} [Fintype V] [DecidableEq V] {K m N : ℕ}
  {site : Fin K → V} {step : V × Fin m ≃ Fin K} {start : V → Fin m → ℕ}
  {F : Flow V K} {γ : Fin K → ℝ} {δ₁ : Fin K → V → ℝ} {δ₂ : Fin K → V → V → ℝ}
  {l : ℝ} {s : V → ℕ}

omit [Fintype V] [DecidableEq V] in
theorem Flow.Symmetric.cut (h : F.Symmetric) {t : ℕ} (ht : t ≤ F.τ) :
    (F.cut t ht).Symmetric :=
  ⟨h.two,h.swap,h.last,h.second⟩

namespace Active

theorem rowOne (hs : Active site step start s) (h : Observed F step start γ δ₁ δ₂ l N)
    {t : ℕ} (ht : t ≤ F.τ) (ht' : F.τ ≤ t + 1) (I : V → Prop) :
    norm 4 (keep (fun _ x => I x) (F.rowOne s)) ≤
      √2 * √l * (gapTwo (F.cut t ht) start I +
        norm 4 (keep (fun _ y => I y) (Matrix.of (F.two 0)))) +
      errOne F m (maskOne site m δ₁) l N I := by
  have h1 := rowOne_before ht ht' h hs.order I
  rw [phaseMean_root h.nonneg, ← mul_assoc, add_assoc] at h1
  refine h1.trans (add_le_add (mul_le_mul_of_nonneg_left (root_two_le (F.cut t ht) start I)
    (mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg _)))
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_two_le ?_) zero_le_two)))
  intro k x
  simp only [keep, of_apply]
  by_cases ha : k.val < s x
  · by_cases hI : I x <;> simp [hI,ha,maskOne,hs.held k x ha]
  · simp [ha]

theorem rowTwo (hs : Active site step start s) (h : Observed F step start γ δ₁ δ₂ l N)
    (hF : F.Symmetric) {t : ℕ} (ht : t ≤ F.τ) (ht' : F.τ ≤ t + 1) (I : V → Prop) :
    norm 4 (keep (fun _ c => I c.1) (F.rowTwo s)) ≤
      √2 * √l * (gapThree (F.cut t ht) start I + startThree F I) +
      errTwo F m (maskTwo site m δ₂) l N I := by
  have h1 := rowTwo_before ht ht' h hs.order (fun c => I c.1)
  rw [phaseMean_root h.nonneg, ← mul_assoc, add_assoc] at h1
  refine h1.trans (add_le_add (mul_le_mul_of_nonneg_left (root_three_le (hF.cut ht) start I)
    (mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg _)))
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_two_le ?_) zero_le_two)))
  intro k c
  simp only [keep, of_apply]
  by_cases ha : k.val < min (s c.1) (s c.2)
  · obtain ⟨h₂,h₃⟩ := lt_min_iff.mp ha
    by_cases hI : I c.1 <;> simp [hI,ha,maskTwo,hs.held k _ h₂,hs.held k _ h₃]
  · simp [ha]

end Active

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end
