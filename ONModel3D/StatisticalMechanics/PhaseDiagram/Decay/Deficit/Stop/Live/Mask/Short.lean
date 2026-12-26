module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Mask.Change

/-! Small unmarked rows at any active endpoint from the tests strictly
before the last step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open Matrix Finset Schatten Endpoint

variable {V : Type} [Fintype V] [DecidableEq V] {K m N : ℕ}
  {site : Fin K → V} {step : V × Fin m ≃ Fin K} {start : V → Fin m → ℕ}
  {F : Flow V K} {γ : Fin K → ℝ} {δ₁ : Fin K → V → ℝ} {δ₂ : Fin K → V → V → ℝ}
  {l : ℝ} {s : V → ℕ}

theorem root_gain_le (hl : l ≤ 4) : √2 * √l ≤ 4 := by
  have h₂ : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have h₃ : √l ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  exact (mul_le_mul h₂ h₃ (Real.sqrt_nonneg l) zero_le_two).trans (by norm_num)

theorem Active.short (hs : Active site step start s) (h : Observed F step start γ δ₁ δ₂ l N)
    (hF : F.Symmetric) (hl : l ≤ 4) {t : ℕ} (ht : t ≤ F.τ) (ht' : F.τ ≤ t + 1)
    {a : ℝ} (ha : 0 ≤ a)
    (hg₂ : gapTwo (F.cut t ht) start (fun _ => True) ≤ a / 100)
    (hg₃ : gapThree (F.cut t ht) start (fun _ => True) ≤ a / 100)
    (hb₂ : norm 4 (keep (fun (_ _ : V) => True) (Matrix.of (F.two 0))) ≤ a / 100)
    (hb₃ : startThree F (fun _ => True) ≤ a / 100)
    (he₁ : errOne F m (maskOne site m δ₁) l N (fun _ => True) ≤ a / 100)
    (he₂ : errTwo F m (maskTwo site m δ₂) l N (fun _ => True) ≤ a / 100) :
    Short F s a := by
  have aux {x y z : ℝ} (hx : x ≤ a / 100) (hy : y ≤ a / 100) (hz : z ≤ a / 100) :
      √2 * √l * (x + y) + z ≤ a := by
    have h₀ := mul_le_mul_of_nonneg_left (add_le_add hx hy)
      (mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg l))
    have h₁ := mul_le_mul_of_nonneg_right (root_gain_le hl)
      (show 0 ≤ a / 100 + a / 100 by positivity)
    linarith
  constructor
  · have h₁ := hs.rowOne h ht ht' (fun _ => True)
    rw [keep_true (fun _ _ => trivial)] at h₁
    exact h₁.trans (aux hg₂ hb₂ he₁)
  · have h₂ := hs.rowTwo h hF ht ht' (fun _ => True)
    rw [keep_true (fun _ _ => trivial)] at h₂
    exact h₂.trans (aux hg₃ hb₃ he₂)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end
