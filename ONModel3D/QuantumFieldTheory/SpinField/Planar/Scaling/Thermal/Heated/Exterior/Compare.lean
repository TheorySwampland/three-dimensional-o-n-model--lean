module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Step

/-! Delete the common exterior point while following one positive
label. The cost can be chosen independently for each endpoint.
An ordinary endpoint pays only the error in the smaller word. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior

open NonGaussian Bridge Bridge.Sector
open Function (update)

variable {I E : Type} [DecidableEq I] [Fintype I] [Fintype E]
    (g : Graph I E) (o : I) (p n : I → ℕ) (w : I → ℝ)
    {i : I} {q Q : I → ℝ}

private theorem paid (h : q ≤ Q)
    (ht : terminal g (hold o 1 q) p n i ≤ terminal g (hold o 0 q) p n i + w i) :
    stop g o p n 1 i q ≤ payment g o p n w
      (vacuum g (hold o 1 Q) / vacuum g (hold o 0 Q)) i q := by
  have hv : vacuum g (hold o 1 q) ≤ vacuum g (hold o 0 q) *
      (vacuum g (hold o 1 Q) / vacuum g (hold o 0 Q)) := by
    rw [← mul_div_assoc]
    exact (le_div_iff₀ (vacuum_pos _ _)).mpr (vacuum_ratio o g h)
  refine (mul_le_mul_of_nonneg_left ht (vacuum_pos _ _).le).trans ?_
  rw [mul_add,payment,stop,mul_right_comm (vacuum g (hold o 0 q))]
  exact add_le_add_left (mul_le_mul_of_nonneg_right hv (terminal_nonneg _ _ _ _ _)) _

theorem compare (hQ : 0 ≤ Q) (hQ' : Q ≤ 1) (hw : 0 ≤ w)
    (ho : residual g 1 (p + Pi.single o 1) n ≤ w o)
    (ht : ∀ q : I → ℝ, 0 ≤ q → q ≤ Q → ∀ i, i ≠ o →
      terminal g (hold o 1 q) p n i ≤ terminal g (hold o 0 q) p n i + w i)
    (a : I) :
    residual g (hold o 1 Q) (p + Pi.single a 1) n ≤
      residual g (hold o 0 Q) (p + Pi.single a 1) n +
        ∑ b, w b * response g (hold o 1 Q) a b := by
  let C := vacuum g (hold o 1 Q) / vacuum g (hold o 0 Q)
  have hC : 0 ≤ C := div_nonneg (vacuum_pos _ _).le (vacuum_pos _ _).le
  have h : word g o p n 1 a Q ≤ majorant g o p n w C a Q := by
    refine Sector.compare g (continuous_word g o p n 1)
      (continuous_majorant g o p n w C) hQ ?_ a
    intro q hq hq' i
    by_cases hi : i = o
    · subst i
      left
      exact (first_hit o g p n hq (hq'.trans hQ') hw ho).trans
        (le_add_of_nonneg_left (mul_nonneg (tagged_nonneg _ _ _ _) hC))
    right
    rw [word_step g o p n zero_le_one hi hq,majorant_step g o p n w C hi hq,add_sub_add_comm]
    refine add_le_of_nonpos_left (sub_nonpos.mpr ?_)
    have hu := continuous_section q i
    refine intervalIntegral.integral_mono_on (show 0 ≤ q i from hq i)
      (((continuous_stop g o p n 1 i).comp hu).intervalIntegrable _ _)
      (((continuous_payment g o p n w C i).comp hu).intervalIntegrable _ _) ?_
    intro t hti
    have he := (update_le q i hti.2).trans hq'
    exact paid g o p n w he (ht _ (update_nonneg hq i hti.1) he i hi)
  apply le_of_mul_le_mul_left _ (vacuum_pos g (hold o 1 Q))
  rw [majorant,word,word,tagged_eq,tagged_eq,endpoint_eq] at h
  rw [mul_add]
  refine h.trans_eq ?_
  have hv := (vacuum_pos g (hold o 0 Q)).ne'
  unfold C
  rw [mul_right_comm (vacuum g (hold o 0 Q)),mul_div_cancel₀ _ hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior
