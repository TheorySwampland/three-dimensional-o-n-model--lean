module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose the report precision for a fixed physical ratio. An
inverse precision power and the amplification of the angular error
are both paid by the same positive excess exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Forecast

theorem scale_power {κ : ℝ} (hκ : 0 < κ) :
    ∃ β ∈ Set.Ioo (0:ℝ) 1, ∃ k : ℕ, ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧
      ∀ A : ℝ, 1 ≤ A → ∃ D : ℝ, 0 < D ∧
      ∀ {t y : ℝ}, 0 < t → t ≤ 1 → 0 ≤ y → y ≤ 800*t →
        let X := A / t^δ
        A ≤ X ∧ 1/X^k + X^4 * y^((2+κ)*β) ≤ D * t^(2+ε) := by
  let β := (2+κ/2)/(2+κ)
  let δ := κ/16
  let ε := κ/4
  let γ := (2+κ)*β
  have hδ : 0 < δ := by unfold δ; positivity
  have hε : 0 < ε := by unfold ε; positivity
  have hβ : β ∈ Set.Ioo (0:ℝ) 1 := by
    refine ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  have hγ : γ = 2+κ/2 := by
    change (2+κ)*((2+κ/2)/(2+κ)) = _
    rw [← mul_div_assoc,mul_div_cancel_left₀ _ (by positivity : (2+κ:ℝ) ≠ 0)]
  have hs : γ-δ*4 = 2+ε := by rw [hγ]; unfold δ ε; ring
  obtain ⟨k,hk⟩ := exists_nat_gt ((2+ε)/δ)
  have hk' : 2+ε ≤ δ*k := by
    have h := (div_lt_iff₀ hδ).mp hk
    linarith
  have hγ₀ : 0 ≤ γ := by rw [hγ]; positivity
  refine ⟨β,hβ,k,δ,ε,hδ,hε,fun A hA => ?_⟩
  let D := 1+A^4*(800:ℝ)^γ
  have hA₀ := zero_lt_one.trans_le hA
  refine ⟨D,by unfold D; positivity,fun {t y} ht htu hy hyt => ?_⟩
  let X := A / t^δ
  have htd : 0 < t^δ := Real.rpow_pos_of_pos ht _
  have hAx : A ≤ X := (le_div_iff₀ htd).mpr
    (mul_le_of_le_one_right hA₀.le (Real.rpow_le_one ht.le htu hδ.le))
  have h₁ : 1/X^k ≤ t^(2+ε) := by
    change 1/(A/t^δ)^k ≤ _
    rw [div_pow,one_div_div,← Real.rpow_mul_natCast ht.le]
    exact (div_le_self (Real.rpow_nonneg ht.le _) (one_le_pow₀ hA)).trans
      (Real.rpow_le_rpow_of_exponent_ge ht htu hk')
  have h₂ : X^4 * y^γ ≤ A^4*(800:ℝ)^γ * t^(2+ε) := by
    calc
      _ ≤ X^4 * (800*t)^γ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy hyt hγ₀) (by positivity)
      _ = A^4*(800:ℝ)^γ * (t^γ / t^(δ*4)) := by
        unfold X
        rw [div_pow,Real.mul_rpow (by norm_num : 0 ≤ (800:ℝ)) ht.le,
          ← Real.rpow_mul_natCast ht.le]
        push_cast
        ring
      _ = _ := by rw [← Real.rpow_sub ht,hs]
  refine ⟨hAx,?_⟩
  change 1/X^k + X^4*y^γ ≤ D*t^(2+ε)
  unfold D
  rw [add_mul,one_mul]
  exact add_le_add h₁ h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Forecast
end
