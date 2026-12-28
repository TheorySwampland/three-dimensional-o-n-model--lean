module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Cumulant.Read

/-! Pass the second and fourth logarithmic derivatives to their
tilted moment formulas, without differentiating a limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Cumulant

open Filter StatisticalMechanics.LeeYang
open scoped Topology

theorem limit {p : ℕ → Polynomial ℝ} {m : ℕ → ℝ}
    (hp : ∀ᶠ l in atTop, (p l).Splits ∧ NonGaussian.LeeYang.Truncation.read (p l) Complex.I ≠ 0)
    (ht : ∀ n, Tendsto (fun l => jet (p l) n) atTop (𝓝 (m n : ℂ))) :
    (m 2 - m 1 ^ 2) +
      (m 4 - 4 * m 1 * m 3 - 3 * m 2 ^ 2 + 12 * m 1 ^ 2 * m 2 - 6 * m 1 ^ 4) / 6 ≤
      2 * m 1 := by
  let c (n : ℕ) : ℂ := m n
  have hs : Tendsto (fun l => second (jet (p l))) atTop (𝓝 (second c)) :=
    (ht 2).sub ((ht 1).pow 2)
  have h₁ := ((ht 1).const_mul 4).mul (ht 3)
  have h₂ := ((ht 2).pow 2).const_mul 3
  have h₃ := (((ht 1).pow 2).const_mul 12).mul (ht 2)
  have h₄ := ((ht 1).pow 4).const_mul 6
  have hf : Tendsto (fun l => fourth (jet (p l))) atTop (𝓝 (fourth c)) :=
    ((((ht 4).sub h₁).sub h₂).add h₃).sub h₄
  have hb : (second c).re + (fourth c).re / 6 ≤ 2 * (c 1).re := by
    refine le_of_tendsto_of_tendsto
      (((Complex.continuous_re.tendsto _).comp hs).add
      (((Complex.continuous_re.tendsto _).comp hf).div_const 6))
      (((Complex.continuous_re.tendsto _).comp (ht 1)).const_mul 2) ?_
    exact hp.mono fun _ h => polynomial h.1 h.2
  have h2 : second c = ((m 2 - m 1 ^ 2 : ℝ) : ℂ) := by
    simp only [second,c,Complex.ofReal_sub,Complex.ofReal_pow]
  have h4 : fourth c = ((m 4 - 4 * m 1 * m 3 - 3 * m 2 ^ 2 +
      12 * m 1 ^ 2 * m 2 - 6 * m 1 ^ 4 : ℝ) : ℂ) := by
    unfold fourth c
    push_cast
    rfl
  rw [h2,h4,Complex.ofReal_re,Complex.ofReal_re] at hb
  exact hb

variable {V : Type} [Fintype V] {N : ℕ+} {i : Fin N}
  {H : (V → Spin N) → ℝ} {f : V → ℝ}

theorem bound (ha : Admits i H) (hf : ∀ x, 0 ≤ f x) :
    let m (n : ℕ) := mean (fun σ => H σ + projection f i σ) (fun σ => projection f i σ ^ n)
    (m 2 - m 1 ^ 2) +
      (m 4 - 4 * m 1 * m 3 - 3 * m 2 ^ 2 + 12 * m 1 ^ 2 * m 2 - 6 * m 1 ^ 4) / 6 ≤
      2 * m 1 := by
  obtain ⟨p,hp,ht⟩ := approximation ha hf
  intro m
  exact limit (m := m) hp ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Cumulant
