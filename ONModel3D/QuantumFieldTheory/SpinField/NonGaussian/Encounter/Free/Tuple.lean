module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Free.Charge

/-! Multiply the two odd-source estimates before summing the four
ordinary endpoints. Endpoints close to the selected tuple make zero
contribution, as encoded in the marked sample. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Free

open MeasureTheory

variable {β : ℝ} [IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)} {m : ℕ}

theorem tuple_bound (hν : IsFreeBoundaryState β ν) (hm : Odd m) :
    ∃ B : ℝ, 0 < B ∧ ∀ (Λ : Finset Site) (a b c d : ↥Λ)
      (W : (Sample → ℝ) →ₗ[ℝ] ℝ), Graph.Pairing (graph β Λ) (location Λ) a b c d W →
      ∀ l : ℕ, 1 ≤ l → ∀ X : Fin m → ↥Λ,
        W (chain l (location Λ ∘ X)) ≤ B * Dipole.harmonic ν (radius l)^m *
          Dipole.magnetic ν (radius l)^2 := by
  obtain ⟨K,hK,h⟩ := source_le hν m
  refine ⟨2 * 12^m * K^2,by positivity,fun Λ a b c d W hw l hl X => ?_⟩
  have hh := Dipole.harmonic_pos hν (radius l)
  have ha := Dipole.magnetic_pos hν (radius l)
  by_cases he : Mark.eligible l (location Λ ∘ X) (Mark.endpoints (location Λ) a b c d)
  · have hi : Function.Injective X := by
      intro i j hij
      by_contra hn
      have hp := he.1 hn
      simp only [Function.comp_apply,hij,dist_self] at hp
      have : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
      exact this.not_ge hp
    have h₁ := h Λ l hl X a c hm he.1 (fun i => ⟨he.2 i 0, he.2 i 2⟩)
    have h₂ := h Λ l hl X b d hm he.1 (fun i => ⟨he.2 i 1, he.2 i 3⟩)
    refine (hw.ordered l X hm hi).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (coefficient_nonneg _)
      (by positivity)) (show (0:ℝ) ≤ 2 * 12^m by positivity)).trans_eq ?_
    rw [← sq,mul_pow,mul_pow,← pow_mul,mul_comm m, pow_mul,Real.sq_sqrt hh.le]
    ring
  · rw [hw.outside l X he]
    positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Free
