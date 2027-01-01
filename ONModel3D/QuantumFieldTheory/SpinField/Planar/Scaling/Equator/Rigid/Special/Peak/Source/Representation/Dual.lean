module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cap.Area
import Mathlib.Algebra.Module.Projective
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Function.L2Space

/-! An integral majorant on any linear family of tests gives a square-integrable density on the sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open scoped Topology ContDiff

open scoped RealInnerProductSpace

private theorem norm_control (x : Lp ℝ 2 Cap.area) :
    (∫ q, |x q| ∂Cap.area) ≤ ‖(memLp_const (μ := Cap.area) (p := 2) (1:ℝ)).toLp _‖ * ‖x‖ := by
  let u := (memLp_const (μ := Cap.area) (p := 2) (1:ℝ)).toLp _
  have he : (∫ q, |x q| ∂Cap.area) = ⟪u, |x|⟫ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_const (μ := Cap.area) (p := 2) (1:ℝ)).coeFn_toLp,
      Lp.coeFn_abs x] with q hu hx
    change u q = 1 at hu
    rw [hu, hx, Real.inner_apply, one_mul]
  rw [he]
  exact (real_inner_le_norm _ _).trans_eq (by rw [norm_abs_eq_norm])

theorem dual {E : Type*} [AddCommGroup E] [Module ℝ E] (T : E →ₗ[ℝ] Lp ℝ 2 Cap.area)
    (L : E →ₗ[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ f, |L f| ≤ C * ∫ q, |T f q| ∂Cap.area) :
    ∃ k : Point 2 → ℝ, Integrable k Cap.area ∧
      ∀ f, L f = ∫ q, T f q * k q ∂Cap.area := by
  obtain ⟨g,hg⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  have he (x : LinearMap.range T) : T (g x) = x := by
    exact congrArg Subtype.val (DFunLike.congr_fun hg x)
  let B := ‖(memLp_const (μ := Cap.area) (p := 2) (1:ℝ)).toLp _‖
  have hb (f : E) : ‖L f‖ ≤ C * B * ‖T f‖ := by
    rw [Real.norm_eq_abs, mul_assoc]
    exact (h f).trans (mul_le_mul_of_nonneg_left (norm_control _) hC)
  let J := (L.comp g).mkContinuous (C*B) (fun x => (hb (g x)).trans_eq (by rw [he]; rfl))
  obtain ⟨V,hV,_⟩ := exists_extension_norm_eq (LinearMap.range T) J
  let k := (InnerProductSpace.toDual ℝ _).symm V
  refine ⟨k, (Lp.memLp k).integrable (by norm_num), fun f => ?_⟩
  have hz := hb (g (T.rangeRestrict f) - f)
  rw [map_sub, map_sub, he, show (T.rangeRestrict f).val = T f from rfl, sub_self, norm_zero, mul_zero,
    norm_le_zero_iff, sub_eq_zero] at hz
  have hi : ⟪k, T f⟫ = L f :=
    InnerProductSpace.toDual_symm_apply.trans ((hV (T.rangeRestrict f)).trans hz)
  rw [← hi, L2.inner_def]
  simp only [Real.inner_apply,mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation
end
