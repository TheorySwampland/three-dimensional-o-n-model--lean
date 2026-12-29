module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower.Raise.Weight

/-! Raise the moment by one power of the square root. Each site receives
its expected share of the common weight budget under the annular law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower

open MeasureTheory

local notation "Ω" => SpinConfiguration 2

variable {I : Type} [Fintype I] {μ ξ : ProbabilityMeasure Ω} {F : I → Ω → ℝ}
    {c : I → ℝ} {k : ℕ} {B K M : ℝ}

private theorem split_power {x y d w : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hd : 0 < d)
    (he : x = B*w*y) (k : ℕ) :
    Real.sqrt d * Real.sqrt x ^ (k+1) ≤
      B * (Real.sqrt x ^ k * w) + Real.sqrt d * (Real.sqrt d ^ (k+1) * y^(k+1)) := by
  have hs := Real.sqrt_nonneg x
  have hb : 0 ≤ B*w := nonneg_of_mul_nonneg_left (he ▸ hx) hy
  rcases le_total (Real.sqrt d * y) (Real.sqrt x) with h|h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    calc
      _ = Real.sqrt x ^ k * (Real.sqrt d * Real.sqrt x) := by rw [pow_succ]; ring
      _ ≤ Real.sqrt x ^ k * (B*w) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hs _)
        apply le_of_mul_le_mul_right _ hy
        calc
          _ = Real.sqrt x * (Real.sqrt d * y) := by ring
          _ ≤ Real.sqrt x * Real.sqrt x := mul_le_mul_of_nonneg_left h hs
          _ = _ := (Real.mul_self_sqrt hx).trans he
      _ = _ := by ring
  · refine le_add_of_nonneg_of_le ?_ ?_
    · rw [← mul_assoc, mul_right_comm]
      exact mul_nonneg hb (pow_nonneg hs _)
    · exact mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ hs h _).trans_eq (mul_pow _ _ _)) (Real.sqrt_nonneg _)

private theorem integrable_of_continuous (ν : ProbabilityMeasure Ω) {f : Ω → ℝ}
    (h : Continuous f) : Integrable f ν.toMeasure :=
  h.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem raise (_hk : 1 ≤ k) (hB : 0 < B) (hK : 0 ≤ K) (hc : ∀ i, 0 < c i)
    (hf : ∀ i, Continuous (F i)) (hn : ∀ i σ, 0 ≤ F i σ)
    (hy : (∫ σ, (1 + (∑ i, F i σ)/B)^(k+1) ∂μ.toMeasure) ≤ M)
    (hw : ∀ i, (∫ σ, Real.sqrt (F i σ)^k * weight B F i σ ∂μ.toMeasure) ≤
      K * Real.sqrt (c i)^k * (∫ σ, weight B F i σ ∂ξ.toMeasure)) :
    ∃ d : I → ℝ, (∀ i, 0 < d i) ∧ (∑ i, d i) ≤ (∑ i, c i) + B ∧
      ∀ i, (∫ σ, Real.sqrt (F i σ)^(k+1) ∂μ.toMeasure) ≤ (K+M) * Real.sqrt (d i)^(k+1) := by
  let a (i : I) := ∫ σ, weight B F i σ ∂ξ.toMeasure
  let d (i : I) := c i + B * a i
  have ha (i) : 0 ≤ a i := integral_nonneg (weight_nonneg hB hn i)
  have hl (i) : c i ≤ d i := le_add_of_nonneg_right (mul_nonneg hB.le (ha i))
  have hd (i) : 0 < d i := (hc i).trans_le (hl i)
  refine ⟨d,hd,?_,?_⟩
  · unfold d
    rw [Finset.sum_add_distrib,← Finset.mul_sum]
    exact add_le_add_right (mul_le_of_le_one_right hB.le (sum_mean_weight ξ hB hf hn)) _
  intro i
  let Y := fun σ => 1 + (∑ j, F j σ)/B
  have hY : Continuous Y :=
    continuous_const.add ((continuous_finsetSum _ fun j _ => hf j).div_const B)
  have hp (σ) : 0 < Y σ := add_pos_of_pos_of_nonneg zero_lt_one
    (div_nonneg (Finset.sum_nonneg fun j _ => hn j σ) hB.le)
  have hx (σ) : F i σ = B * weight B F i σ * Y σ := by
    have hn' := denominator_pos hB hn σ
    unfold weight Y
    rw [← div_self hB.ne', ← add_div]
    field_simp
  have hi := integrable_of_continuous μ (((hf i).sqrt.pow k).mul (continuous_weight hB hf hn i))
  have hj := integrable_of_continuous μ (hY.pow (k+1))
  have hg := integrable_of_continuous μ ((hf i).sqrt.pow (k+1))
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr (hd i))
  have hv := integral_mono (hg.const_mul (Real.sqrt (d i)))
    ((hi.const_mul B).add ((hj.const_mul (Real.sqrt (d i)^(k+1))).const_mul (Real.sqrt (d i))))
    (fun σ => split_power (hn i σ) (hp σ) (hd i) (hx σ) k)
  have he := integral_add (hi.const_mul B)
    ((hj.const_mul (Real.sqrt (d i)^(k+1))).const_mul (Real.sqrt (d i)))
  simp only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply] at he hv
  rw [he] at hv
  simp only [integral_const_mul] at hv
  refine hv.trans ?_
  have hb : B * a i ≤ d i := le_add_of_nonneg_left (hc i).le
  have ht := (hw i).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (hl i)) k)
      hK) (ha i))
  have hs : Real.sqrt (d i) * Real.sqrt (d i) = d i := Real.mul_self_sqrt (hd i).le
  calc
    _ ≤ B * (K * Real.sqrt (d i)^k * a i) +
        Real.sqrt (d i) * (Real.sqrt (d i)^(k+1) * M) :=
      add_le_add (mul_le_mul_of_nonneg_left ht hB.le)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy (by positivity)) (by positivity))
    _ = K * Real.sqrt (d i)^k * (B * a i) +
        Real.sqrt (d i) * (Real.sqrt (d i)^(k+1) * M) := by ring
    _ ≤ K * Real.sqrt (d i)^k * d i +
        Real.sqrt (d i) * (Real.sqrt (d i)^(k+1) * M) := by gcongr
    _ = _ := by
      rw [pow_succ]
      linear_combination - K * Real.sqrt (d i)^k * hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower
end
