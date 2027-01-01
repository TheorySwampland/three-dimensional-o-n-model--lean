module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Filter.Projection
import Mathlib.Tactic.Linarith

/-! Choose one right inverse on the projected range. Both the
operator norm and the norm of the quarter vector are controlled
by its finite-dimensional argument. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Filtered

open UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (expect)
open scoped InnerProductSpace Real

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω x y z : H}

local instance liftReal : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

theorem lift (u : Cyclic M Ω) (v : Cyclic M.commutant Ω)
    (L : Submodule ℝ H) [FiniteDimensional ℝ L] :
    ∃ A ≥ (1:ℝ), ∀ z : H, ‖z‖ ≤ 1 → polar (standard u v) z = z →
      ∃ X : Row.self M, ‖X‖ ≤ A ∧ ‖Row.quarter u v X-z‖ ≤ A ∧ Row.quarter u v X-z ∈ Lᗮ := by
  let P := L.orthogonalProjectionOnto
  let Q := Row.quarter u v
  let T := P.toLinearMap.comp Q
  let _ : FiniteDimensional ℝ (LinearMap.range T) :=
    FiniteDimensional.of_injective (LinearMap.range T).subtype (LinearMap.range T).subtype_injective
  obtain ⟨g,hg⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  let G := g.toContinuousLinearMap
  let H₀ := (Q.comp g).toContinuousLinearMap
  refine ⟨‖G‖+‖H₀‖+1,le_add_of_nonneg_left (add_nonneg (norm_nonneg G) (norm_nonneg H₀)),
    fun z hz hJ => ?_⟩
  obtain ⟨Y,hY⟩ := match_band u v hJ L
  have he : T Y = P z := by
    have ht := L.orthogonalProjectionOnto_eq_zero_iff.mpr hY
    rw [map_sub,sub_eq_zero] at ht
    exact ht
  let a := T.rangeRestrict Y
  have ha : ‖a‖ ≤ 1 := by
    change ‖T Y‖ ≤ 1
    rw [he]
    exact (L.norm_orthogonalProjectionOnto_apply_le z).trans hz
  have hX : T (g a) = P z :=
    (congrArg Subtype.val (DFunLike.congr_fun hg a) : T (g a) = T Y).trans he
  have h₁ : ‖g a‖ ≤ ‖G‖ := (G.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg G) ha)
  have h₂ : ‖Q (g a)‖ ≤ ‖H₀‖ :=
    (H₀.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg H₀) ha)
  refine ⟨g a,by linarith only [h₁,norm_nonneg H₀],(norm_sub_le _ _).trans ?_,
    L.orthogonalProjectionOnto_eq_zero_iff.mp ?_⟩
  · exact add_le_add (h₂.trans (le_add_of_nonneg_left (norm_nonneg G))) hz
  rw [map_sub]
  exact sub_eq_zero.mpr hX

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Filtered
end
