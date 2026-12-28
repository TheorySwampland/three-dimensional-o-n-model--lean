module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Line

/-! The unweighted fixed-ratio estimates imply the history comparison
in Ir4. The ratio between consecutive weights is controlled only from
above, by the spectral bound at the current physical radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared

variable {α D : ℝ} {d : ℝ → ℝ} {m C : ℝ → ℝ → ℝ}

/-- An outer test bound and outward comparison on the original walls
suffice. No estimate on a historical maximum is assumed. -/
theorem Comparison.of_wall (hα : 0 ≤ α) (hd : ∀ s, 1 ≤ s → d s ≤ 11/4) (hD : 1 ≤ D)
    (ht : ∀ r, 1 ≤ r → ∀ s, r ≤ s →
      0 ≤ C r s ∧ C r s ≤ D * m r s ∧ m r (2*s) ≤ D * m r s) :
    Comparison α d m C := by
  let E := (2 : ℝ)^(11/4 : ℝ)
  have hE : 1 ≤ E := Real.one_le_rpow one_le_two (by norm_num)
  have hD₀ := zero_lt_one.trans_le hD
  have hED := le_mul_of_one_le_left hD₀.le hE
  refine ⟨E * D, hD₀.trans_le hED, fun r hr k => ?_⟩
  let s := (2 : ℝ)^k * r
  have hrs : r ≤ s := le_mul_of_one_le_left (zero_le_one.trans hr) (one_le_pow₀ one_le_two)
  obtain ⟨hC, hu, hg⟩ := ht r hr s hrs
  have hm := nonneg_of_mul_nonneg_right (hC.trans hu) hD₀
  have hw := (weight_pos d r k).le
  have hw₀ : 0 ≤ wall d m r k := mul_nonneg hw hm
  have hlo := wall_le_history α d m r k
  have hn := hw₀.trans hlo
  refine ⟨mul_nonneg hw hC, ?_, ?_⟩
  · calc
      _ ≤ weight d r k * (D * m r s) := mul_le_mul_of_nonneg_left hu hw
      _ = D * wall d m r k := mul_left_comm _ _ _
      _ ≤ _ := mul_le_mul hED hlo hw₀ (hD₀.trans_le hED).le
  · rw [history_succ]
    refine max_le (mul_le_mul_of_nonneg_right ?_ hn) ?_
    · exact (Real.rpow_le_one_of_one_le_of_nonpos one_le_two
        (neg_nonpos.mpr hα)).trans (hD.trans hED)
    · have he : (2 : ℝ)^d s ≤ E :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (hd s (hr.trans hrs))
      rw [wall, weight, pow_succ', mul_assoc (2 : ℝ) (2^k) r]
      calc
        _ ≤ (2 : ℝ)^d s * weight d r k * (D * m r s) :=
          mul_le_mul_of_nonneg_left hg (mul_nonneg (by positivity) hw)
        _ = (2 : ℝ)^d s * D * wall d m r k := by
          unfold wall
          dsimp [s]
          ring
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right he hD₀.le)
          hlo hw₀ (hD₀.trans_le hED).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared
