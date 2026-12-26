module

public import ONModel3D.StatisticalMechanics.Cylinder.Count.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The accuracy required of finitely many moments is independent of the index types, points and multiplicities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Count

open Set

theorem approximate (B : ℝ) {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε)
    {f : ℝ → ℝ} (hf : Continuous f) :
    ∃ n : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ {ι κ : Type} {s : Series ι} {t : Series κ}, s.Control B M → t.Control B M →
        (∀ k ≤ n, |s.moment k - t.moment k| ≤ δ) → |s.test f - t.test f| < ε := by
  let η := ε / 4 / M
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 B f hf.continuousOn η hη
  have hc := coefSum_nonneg p
  let δ := ε / 4 / (coefSum p + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨p.natDegree, δ, hδ, ?_⟩
  intro ι κ s t hs ht hm
  have h₁ := hs.error p.continuous hf hη.le (fun x hx => (hp x hx).le)
  have h₂ := ht.error p.continuous hf hη.le (fun x hx => (hp x hx).le)
  have h₃ := polynomial_le hs ht p hm
  have h₄ : M * η = ε / 4 := mul_div_cancel₀ _ hM.ne'
  have h₅ : (coefSum p + 1) * δ = ε / 4 :=
    mul_div_cancel₀ _ (by positivity : 0 < coefSum p + 1).ne'
  exact abs_lt.mpr (by
    constructor <;> linarith only [(abs_le.mp h₁).1, (abs_le.mp h₁).2,
      (abs_le.mp h₂).1, (abs_le.mp h₂).2, (abs_le.mp h₃).1, (abs_le.mp h₃).2,
      h₄, h₅, hδ, hε])

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Count
end
