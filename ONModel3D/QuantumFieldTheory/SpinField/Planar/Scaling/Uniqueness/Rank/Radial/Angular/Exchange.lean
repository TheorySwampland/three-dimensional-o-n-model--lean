module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer.Reflect

/-! A pair of formal adjoints acts boundedly on all finite linear
combinations as soon as the doubled orbit has one exponential rate.
No independence of the labels is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Stress.Insertion.Radial.Buffer (orbit_bound)
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A I : Type} [Fintype I] {L : ℝ}

private theorem exchange_sum (x y u v : I → H) (c : I → ℝ)
    (h : ∀ i j, ⟪x i,y j⟫_ℝ = ⟪u i,v j⟫_ℝ) :
    ⟪∑ i, c i • x i, ∑ j, c j • y j⟫_ℝ =
      ⟪∑ i, c i • u i, ∑ j, c j • v j⟫_ℝ := by
  simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,h]

private theorem growth (F : A → H) (φ : A → A) (hL : 0 < L)
    (hb : ∀ a, ∃ B, ∀ m : ℕ, ‖F ((φ^[m]) a)‖ ≤ B * L^m)
    (hs : ∀ a b, ⟪F (φ a), F b⟫_ℝ = ⟪F a, F (φ b)⟫_ℝ)
    (w : I → A) (c : I → ℝ) :
    ‖∑ i, c i • F (φ (w i))‖ ≤ L * ‖∑ i, c i • F (w i)‖ := by
  let v := fun m : ℕ => ∑ i, c i • F ((φ^[m]) (w i))
  let u := fun m : ℕ => (L^m)⁻¹ • v m
  have hu : ∃ B, ∀ m, ‖u m‖ ≤ B := by
    choose B hB using hb
    refine ⟨∑ i, ‖c i‖ * B (w i),fun m => ?_⟩
    rw [show u m = _ • v m from rfl,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (pow_pos hL _)),inv_mul_le_iff₀ (pow_pos hL _)]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (hB (w i) m) (norm_nonneg _)).trans_eq (by ring)
  have hv (m n : ℕ) : ⟪v (m+1),v n⟫_ℝ = ⟪v m,v (n+1)⟫_ℝ := by
    refine exchange_sum _ _ _ _ c fun i j => ?_
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',hs]
  have ht (m n : ℕ) : ⟪u (m+1),u n⟫_ℝ = ⟪u m,u (n+1)⟫_ℝ := by
    unfold u
    rw [real_inner_smul_left,real_inner_smul_right,real_inner_smul_left,
      real_inner_smul_right,hv,pow_succ,pow_succ,mul_inv,mul_inv]
    ring
  have h := orbit_bound u hu ht 1
  simp only [u,pow_zero,pow_one,inv_one,one_smul,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hL),inv_mul_le_iff₀ hL] at h
  exact h

theorem exchange (F : A → H) (P Q : A → A) (hL : 0 < L)
    (hb : ∀ a, ∃ B, ∀ m : ℕ, ‖F (((Q ∘ P)^[m]) a)‖ ≤ B * (L^2)^m)
    (hs : ∀ a b, ⟪F (P a),F b⟫_ℝ = ⟪F a,F (Q b)⟫_ℝ)
    (w : I → A) (c : I → ℝ) :
    ‖∑ i, c i • F (P (w i))‖ ≤ L * ‖∑ i, c i • F (w i)‖ := by
  have ht (a b) : ⟪F ((Q ∘ P) a),F b⟫_ℝ = ⟪F a,F ((Q ∘ P) b)⟫_ℝ := by
    rw [Function.comp_apply,Function.comp_apply,← hs,real_inner_comm,← hs,real_inner_comm]
  have hu := growth F (Q ∘ P) (sq_pos_of_pos hL) hb ht w c
  apply le_of_sq_le_sq _ (mul_nonneg hL.le (norm_nonneg _))
  rw [← real_inner_self_eq_norm_sq,exchange_sum _ _ (fun i => F (w i))
    (fun i => F ((Q ∘ P) (w i))) c (fun i j => hs _ _)]
  exact (real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
