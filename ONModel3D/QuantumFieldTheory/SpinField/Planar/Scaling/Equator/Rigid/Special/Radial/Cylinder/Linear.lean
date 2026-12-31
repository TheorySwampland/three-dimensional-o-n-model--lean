module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder.Side
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Real and complex linearity of both readings with independent trace estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder

open Filter Set MeasureTheory
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q d M : ℝ} {F G : ℝ → ℂ → Fin 3 → E}

theorem cap_add (hq : 0 < q) (hd : 0 < d) (hF : Regular q d F) (hG : Regular q d G) :
    cap q d (F + G) = cap q d F + cap q d G := by
  unfold cap
  rw [← integral_add (hF.cap_integrable hq hd) (hG.cap_integrable hq hd)]
  refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ => ?_
  simp only [Pi.add_apply,smul_add,integral_add (hF.cap_slice hq hτ) (hG.cap_slice hq hτ)]

theorem side_add {N : ℝ} (hq : 0 < q) (hd : 0 < d)
    (hF : Regular q d F) (hG : Regular q d G)
    (hM : EdgeBound q d F M) (hN : EdgeBound q d G N) :
    side q d (F + G) = side q d F + side q d G := by
  unfold side
  rw [← integral_add (hF.side_integrable hq hd hM) (hG.side_integrable hq hd hN)]
  refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ => ?_
  have h : edge q (F + G) τ = fun z => edge q F τ z + edge q G τ z := by
    funext z
    simp only [edge,Pi.add_apply,smul_add]
    exact add_add_add_comm ..
  rw [h,integral_add (hF.edge_slice hq hτ) (hG.edge_slice hq hτ),smul_add]

variable {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
  [SMulCommClass ℝ 𝕜 E]

theorem cap_smul (q d : ℝ) (a : 𝕜) (F : ℝ → ℂ → Fin 3 → E) :
    cap q d (a • F) = a • cap q d F := by
  simp only [cap,Pi.smul_apply,smul_comm _ a,integral_smul]

theorem side_smul (q d : ℝ) (a : 𝕜) (F : ℝ → ℂ → Fin 3 → E) :
    side q d (a • F) = a • side q d F := by
  have h (τ : ℝ) : edge q (a • F) τ = fun z => a • edge q F τ z := by
    funext z
    simp only [edge,Pi.smul_apply,smul_add,smul_comm _ a]
  simp only [side,h,integral_smul,smul_comm _ a]

theorem cap_real (q d : ℝ) (F : ℝ → ℂ → Fin 3 → ℝ) :
    cap q d (fun τ z i => (F τ z i : ℂ)) = Complex.ofReal (cap q d F) := by
  simp only [cap,← Complex.coe_smul,smul_eq_mul,Complex.ofReal_mul,← integral_complex_ofReal]

theorem side_real (q d : ℝ) (F : ℝ → ℂ → Fin 3 → ℝ) :
    side q d (fun τ z i => (F τ z i : ℂ)) = Complex.ofReal (side q d F) := by
  have h (τ : ℝ) : edge q (fun τ z i => (F τ z i : ℂ)) τ =
      fun z => Complex.ofReal (edge q F τ z) := by
    funext z
    simp only [edge,← Complex.coe_smul,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_add]
  simp only [side,h,← integral_complex_ofReal,← Complex.coe_smul,smul_eq_mul,Complex.ofReal_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder
end
