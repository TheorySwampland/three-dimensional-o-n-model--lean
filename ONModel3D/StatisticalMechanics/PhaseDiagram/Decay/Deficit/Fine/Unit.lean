module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Geometric
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count.Result

/-! The operator estimate is in units of the square root of the summed variance.
This normalization is uniform over the diameter classes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine

open Finset MeasureTheory Cumulant.Count

variable {ι : Type} [DecidableEq ι] [Fintype ι] {r n : ℕ} {b R L ρ M B : ℝ}
  {i j : Fin r} {f : (ι → Site) → ℝ}

theorem Pointwise.div (h : Pointwise M L B f) (c : ℝ) (hc : 0 < c) :
    Pointwise M L (B/c) (fun y => f y / c) := by
  intro x z d T hw hr
  have he : mixed T (fun y => f y / c) x z = mixed T f x z / c := by
    simp [mixed,alt, sum_div,mul_div_assoc]
  rw [he, abs_div, abs_of_pos hc,div_mul_eq_mul_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (h _ _ _ _ hw hr) hc.le

/-- Absolute point estimate for the normalized cumulant. -/
def amount (n r : ℕ) (R L b ρ : ℝ) : ℝ :=
  (n:ℝ)^(3054*r) * (b*(R/L)^ρ)^r / √(R^3*b^2)^r

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {a b' : Fin N}
  {β : ℝ} {m : ℕ}

theorem signal_point (h : Setting β ν a b') (hρ₀ : 1 ≤ ρ) (hρ : ρ ≤ 1.0001) (C₀ : ℝ) :
    ∃ n₀ : ℕ, 15 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ R : ℕ, 1 ≤ R → IsRecord (double a b' ν) ρ C₀ R →
      ∀ L : ℝ, 1 ≤ L → L ≤ R → ∀ r : ℕ, 2 ≤ r → 26*r ≤ n →
        Pointwise (ι := Fin r) ((n:ℝ)^20) L (amount n r R L (double a b' ν R) ρ)
          (Tensor.joint (state ν.toMeasure) (signalAt a b' ν R)) := by
  obtain ⟨n₀,hn₀,hp⟩ := Fine.kernel_point h hρ₀ hρ C₀
  refine ⟨n₀,hn₀,fun n hn R hR hr L hL hLR r h₂ h₃ => ?_⟩
  have hb := (Growth.profile h.state h.ne).double_pos R
  have h₀ : 0 < unit a b' ν R := by unfold unit; positivity
  have h₁ := hp n hn R hR hr L hL hLR (Fin r) (by simpa using h₂) (by simpa using h₃)
  rw [Fintype.card_fin] at h₁
  have he : (Tensor.joint (ι := Fin r) (state ν.toMeasure) (signalAt a b' ν R)) =
      (fun y => kernel a b' ν y / √(unit a b' ν R)^r) := by
    funext y
    have hs := cumulant_scale ν.toMeasure √(unit a b' ν R) (fun k => amp a b' (y k)) univ
    rw [card_univ, Fintype.card_fin] at hs
    exact hs
  rw [he]
  exact h₁.div _ (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine
end
