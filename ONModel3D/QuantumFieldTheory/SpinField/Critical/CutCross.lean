module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutRotation

/-! Compare the difference of the two four-point pairings in the
boundary current to their sum, as in continuity/cut.md (6)–(7). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Cut

open MeasureTheory StatisticalMechanics.PhaseDiagram

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

theorem integral_cross_sum_swap (hs : IsSpinSymmetric ν) (i j : Fin N) (x y a b : Site) :
    (∫ σ, cross i j b a σ * sumCross i j x y σ ∂ν.toMeasure) =
      ∫ σ, cross i j a b σ * sumCross i j x y σ ∂ν.toMeasure := by
  let U := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
  have he (σ : SpinConfiguration N) (u v : Site) :
      cross i j u v (rotate U σ) = cross i j v u σ := by
    change (σ u).val (Equiv.swap i j i) * (σ v).val (Equiv.swap i j j) = _
    rw [Equiv.swap_apply_left,Equiv.swap_apply_right,cross,mul_comm]
  have hc : Continuous fun σ => cross i j a b σ * sumCross i j x y σ :=
    (continuous_cross _ _ _ _).mul (continuous_sumCross _ _ _ _)
  have ht := hs.integral_rotate U hc
  simp only [sumCross,he] at ht
  simp only [add_comm (cross i j y x _) (cross i j x y _)] at ht
  exact ht

def current (i j : Fin N) (x y : Site) (σ : SpinConfiguration N) : ℝ :=
  cross i j x y σ - cross i j y x σ

theorem continuous_current (i j : Fin N) (x y : Site) : Continuous (current i j x y) :=
  (continuous_cross _ _ _ _).sub (continuous_cross _ _ _ _)

theorem cross_current_bound (hs : IsSpinSymmetric ν) (h : i ≠ j)
    (hp : HasPositiveSpinMoments ν) (x y a b : Site) :
    4 * |∫ σ, cross i j a b σ * current i j x y σ ∂ν.toMeasure| ≤
      ∫ σ, (fourCharge i j x y a b σ).re ∂ν.toMeasure := by
  have hi (u v : Site) : Integrable
      (fun σ => cross i j a b σ * cross i j u v σ) ν.toMeasure :=
    ((continuous_cross i j _ _).mul (continuous_cross i j _ _)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [integral_fourCharge hs h,integral_sumCross,integral_cross_sum_swap hs i j x y a b]
  simp only [current,sumCross,mul_add,mul_sub,integral_add (hi x y) (hi y x),
    integral_sub (hi x y) (hi y x)]
  have h1 := integral_cross_nonneg hp i j x y a b
  have h2 := integral_cross_nonneg hp i j y x a b
  have hu {r s : ℝ} (h1 : 0 ≤ r) (h2 : 0 ≤ s) : |r-s| ≤ r+s :=
    abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩
  linarith only [hu h1 h2]

theorem FourBound.current (hf : FourBound ν i j) (hs : IsSpinSymmetric ν) (h : i ≠ j)
    (hp : HasPositiveSpinMoments ν) (x y a b : Site) :
    (N:ℝ)^2 * |∫ σ, cross i j a b σ * Cut.current i j x y σ ∂ν.toMeasure| ≤
      Real.exp 2 * ((spinTwoPoint ν (x-a) + spinTwoPoint ν (y-a)) *
        (spinTwoPoint ν (x-b) + spinTwoPoint ν (y-b))) := by
  have hl := mul_le_mul_of_nonneg_left (cross_current_bound hs h hp x y a b) (sq_nonneg (N:ℝ))
  linarith only [hl.trans (hf x y a b)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Cut
end
