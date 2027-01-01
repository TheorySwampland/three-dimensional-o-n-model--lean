module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Row.Bound
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.Positivity

/-! A bounded Hilbert vector represents the vacuum row on
self-adjoint preparations at the quarter turn, and hence the
original form on all bounded preparations. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Row

open Real UniqueCFT.Modular
open Refined.Blend (Affine Polynomial)
open Cap.Local (response)
open scoped InnerProductSpace

private theorem extension {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : E →ₗ[ℝ] H) (L : E →ₗ[ℝ] ℝ) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ v, |L v| ≤ C * ‖T v‖) :
    ∃ w : H, ‖w‖ ≤ C ∧ ∀ v, L v = ⟪w,T v⟫_ℝ := by
  obtain ⟨g,hg⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  have he (x : LinearMap.range T) : T (g x) = x :=
    congrArg Subtype.val (DFunLike.congr_fun hg x)
  have hb (x : LinearMap.range T) : ‖(L.comp g) x‖ ≤ C*‖x‖ := by
    rw [LinearMap.comp_apply,Real.norm_eq_abs]
    exact (h _).trans_eq (by rw [he]; rfl)
  let J := (L.comp g).mkContinuous C hb
  obtain ⟨V,hV,hN⟩ := exists_extension_norm_eq (LinearMap.range T) J
  let w := (InnerProductSpace.toDual ℝ H).symm V
  refine ⟨w,((InnerProductSpace.toDual ℝ H).symm.norm_map V).trans_le
    (hN.trans_le ((L.comp g).mkContinuous_norm_le hc hb)),fun v => ?_⟩
  have hz := h (g (T.rangeRestrict v) - v)
  rw [map_sub,map_sub,he,show (T.rangeRestrict v).val = T v from rfl,sub_self,norm_zero,mul_zero,
    abs_nonpos_iff,sub_eq_zero] at hz
  exact hz.symm.trans ((hV (T.rangeRestrict v)).symm.trans InnerProductSpace.toDual_symm_apply.symm)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω : H} {P : ℝ} {F : H → ℝ} {m : ℕ}

local instance : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

theorem vector (u : Cyclic M Ω) (v : Cyclic M.commutant Ω)
    (h : Affine M Ω F) (hΩ : ‖Ω‖ = 1) (hp : Polynomial M Ω F P m) (hP : 0 ≤ P) :
    ∃ w : H, ‖w‖ ≤ 162*P*Projection.budget m ∧
      (∀ Y ∈ M.commutant, star Y = Y → response F Ω (Y Ω) =
        (⟪w,Quarter.test v (by rwa [VonNeumannAlgebra.commutant_commutant]) Y (π/2)⟫_ℂ).re) ∧
      ∀ Y ∈ M.commutant, F (Y Ω) = (⟪w,Gap.start u v Y⟫_ℂ).re := by
  have hb := mul_nonneg (by positivity : 0 ≤ 162*P) (Projection.budget_nonneg m)
  obtain ⟨w,hw,he⟩ := extension (opposite u v) (line h) hb (weak u v h hΩ hp hP).bound
  have hz (Y) := he Y
  simp only [real_inner_eq_re_inner ℂ] at hz
  refine ⟨w,hw,fun Y hy hs => hz ⟨Y,hy,hs⟩,fun Y hy => ?_⟩
  rw [← Local.response_square h hy]
  exact hz ⟨_,mul_mem (star_mem hy) hy,by simp⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Row
