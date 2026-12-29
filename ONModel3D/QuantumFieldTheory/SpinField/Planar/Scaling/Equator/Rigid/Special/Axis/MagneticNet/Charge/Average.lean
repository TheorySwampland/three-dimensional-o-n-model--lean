module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Charge.Average.Vacuum

/-! The character average preserves every matrix element already transforming by the chosen character. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Charge

open Set
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Modular (Cyclic)
open scoped ComplexConjugate InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Subgroup (Motion H)} {χ : D → ℂ} {M : VonNeumannAlgebra H}
    {Ω : H} {A E : H →L[ℂ] H}

theorem character_coefficient (hΩ : ∀ u : D, u.val Ω = Ω) (hc : Cyclic M.commutant Ω)
    (hm : ∀ u : D, conjugate u.val M ≤ M) (hχ : ∀ u : D, ‖χ u‖ = 1)
    (hA : A ∈ M) (hE : E ∈ M) (he : E Ω ∈ characterHull D χ (A Ω))
    (x y : H)
    (hxy : ∀ u : D, ⟪x,u.val.conjStarAlgEquiv A y⟫_ℂ = χ u * ⟪x,A y⟫_ℂ) :
    ⟪x,E y⟫_ℂ = ⟪x,A y⟫_ℂ := by
  have htwist (u : D) : ⟪x,twistedOperator χ u A y⟫_ℂ = ⟪x,A y⟫_ℂ := by
    rw [twistedOperator,smul_apply,inner_smul_right,hxy,← mul_assoc,character_cancel (hχ u),one_mul]
  have hb (B : H →L[ℂ] H) (hB : B ∈ M.commutant) :
      ‖⟪x,E (B Ω)⟫_ℂ - ⟪x,A y⟫_ℂ‖ ≤ ‖x‖ * ‖A‖ * ‖B Ω - y‖ := by
    have hp := characterHull_bound he ((innerSL ℂ x).comp B) ⟪x,A y⟫_ℂ
      (‖x‖ * ‖A‖ * ‖B Ω - y‖) (fun u => by
        change ‖⟪x,B (conj (χ u) • u.val (A Ω))⟫_ℂ - ⟪x,A y⟫_ℂ‖ ≤ _
        rw [← twistedOperator_vacuum (χ := χ) (A := A) hΩ u,
          apply_commutant_vacuum (twistedOperator_mem hm hA u) hB,
          ← htwist u, ← inner_sub_right, ← map_sub]
        refine (norm_inner_le_norm (𝕜 := ℂ) x (twistedOperator χ u A (B Ω - y))).trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (twistedOperator_bound (A := A) hχ u (B Ω - y))
          (norm_nonneg x))
    change ‖⟪x,B (E Ω)⟫_ℂ - ⟪x,A y⟫_ℂ‖ ≤ _ at hp
    rwa [apply_commutant_vacuum hE hB] at hp
  have hdense : DenseRange (fun B : M.commutant.toStarSubalgebra => B.val Ω) := hc
  have hfinal : ‖⟪x,E y⟫_ℂ - ⟪x,A y⟫_ℂ‖ ≤ ‖x‖ * ‖A‖ * ‖y - y‖ :=
    hdense.induction_on
      (p := fun z => ‖⟪x,E z⟫_ℂ - ⟪x,A y⟫_ℂ‖ ≤ ‖x‖ * ‖A‖ * ‖z - y‖)
      y (isClosed_le (by fun_prop) (by fun_prop)) (fun B => hb B.val B.property)
  rw [sub_self,norm_zero,mul_zero] at hfinal
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hfinal)

theorem character_average (D : Subgroup (Motion H))
    (hd : ∀ u v : D, Commute u.val v.val)
    (hcompact : ∀ x : H, IsCompact (closure (range fun u : D => u.val x)))
    (hΩ : ∀ u : D, u.val Ω = Ω) (hc : Cyclic M.commutant Ω)
    (hm : ∀ u : D, conjugate u.val M ≤ M)
    (χ : D → ℂ) (hχ : ∀ u, ‖χ u‖ = 1) (hχm : ∀ u v, χ (u * v) = χ u * χ v)
    (A : H →L[ℂ] H) (hA : A ∈ M) :
    ∃ E ∈ M, (∀ u : D, u.val.conjStarAlgEquiv E = χ u • E) ∧
      ∀ x y : H,
        (∀ u : D, ⟪x,u.val.conjStarAlgEquiv A y⟫_ℂ = χ u * ⟪x,A y⟫_ℂ) → ⟪x,E y⟫_ℂ = ⟪x,A y⟫_ℂ := by
  obtain ⟨E,hE,_,he,hfix⟩ := character_vacuum_average hd hcompact hΩ hc hm hχ hχm hA
  exact ⟨E,hE,hfix,character_coefficient hΩ hc hm hχ hA hE he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Charge
end
