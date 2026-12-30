module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Commutant
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Average

/-! The invariant replacement of a local operator has the same matrix
elements between vectors which are fixed by the symmetry group. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry
open scoped InnerProductSpace

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {j : E →ₗᵢ[ℂ] H} {D : VonNeumannAlgebra H}
  {C : Set ℂ} {A : H →L[ℂ] H}

omit [CompleteSpace H] in
private theorem closer {a b t : H} (h : ∀ c : ℂ, ‖b - c • t‖ ≤ ‖a - c • t‖) :
    ⟪t,b⟫_ℂ = ⟪t,a⟫_ℂ := by
  have hs (c : ℂ) : 2 * (c * ⟪b - a,t⟫_ℂ).re ≥ ‖b‖^2 - ‖a‖^2 := by
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) (h c) 2
    rw [@norm_sub_sq ℂ,@norm_sub_sq ℂ,inner_smul_right,inner_smul_right] at h₁
    simp only [RCLike.re_eq_complex_re] at h₁
    rw [inner_sub_left,mul_sub,Complex.sub_re]
    linarith
  suffices hz : ⟪b - a,t⟫_ℂ = 0 by
    have hc := congrArg (starRingEnd ℂ) hz
    rw [inner_conj_symm,map_zero,inner_sub_right] at hc
    exact sub_eq_zero.mp hc
  by_contra hn
  let w := ⟪b - a,t⟫_ℂ
  have hw : 0 < ‖w‖^2 := pow_pos (norm_pos_iff.mpr hn) 2
  obtain ⟨n,hn'⟩ := exists_nat_gt (|‖b‖^2 - ‖a‖^2| / ‖w‖^2)
  have h₁ := hs (-((n:ℂ) * starRingEnd ℂ w))
  have he : (-((n:ℂ) * starRingEnd ℂ w) * w).re = -(n * ‖w‖^2) := by
    rw [neg_mul,mul_assoc,Complex.conj_mul',Complex.neg_re]
    norm_cast
  change 2 * (-((n:ℂ) * starRingEnd ℂ w) * w).re ≥ _ at h₁
  rw [he] at h₁
  have h₂ := (div_lt_iff₀ hw).mp hn'
  have h₃ := neg_abs_le (‖b‖^2 - ‖a‖^2)
  have h₄ : 0 ≤ (n:ℝ) * ‖w‖^2 := by positivity
  linarith

/-- An invariant local operator with the same matrix elements between all
vectors fixed by the symmetry group. -/
theorem mean (m : Magnetic Ω M j D) (h : Ambient Ω M) (ho : IsOpen C)
    (hb : Bornology.IsBounded C) (hA : A ∈ M C) :
    ∃ B ∈ M C, Symmetric M j B ∧ ∀ z t : H, (∀ u : stabilizer M j, u.val z = z) →
      (∀ u : stabilizer M j, u.val t = t) → ⟪t,B z⟫_ℂ = ⟪t,A z⟫_ℂ := by
  obtain ⟨B,hm,hs,hc⟩ := average m h ho hb hA
  refine ⟨B,hm,hs,fun z t hz ht => closer fun c => hc z (c • t) _ fun u => ?_⟩
  rw [u.val.symm_apply_eq.mpr (hz u).symm]
  conv_lhs => rw [← ht u,← map_smul,← map_sub]
  exact (u.val.norm_map _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial
