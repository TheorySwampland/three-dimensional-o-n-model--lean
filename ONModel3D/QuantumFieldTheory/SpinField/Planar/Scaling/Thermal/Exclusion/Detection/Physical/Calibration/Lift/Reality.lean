module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Frame
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-! A complex operator extending a contraction on the real form is
a contraction. Its adjoint extends the real adjoint as well. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Lift

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Equator.Rigid.Special.Axis.Purity (Realizes)
open Selection.Threshold (Fiber)
open ContinuousLinearMap (adjoint adjoint_inner_left)
open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {P : Fiber} {Θ : Conjugation H} {j : P.E → H}
    (hj : Realizes Θ P j)

include hj

theorem decompose (w : H) : ∃ x y, w = j x + Complex.I • j y := by
  have hs (v : H) : ∃ x, j x = (1/2 : ℂ) • (v + Θ.act v) := by
    apply hj.onto
    rw [map_smulₛₗ,map_add,Θ.twice,add_comm,map_div₀,map_one,map_ofNat]
  obtain ⟨x,hx⟩ := hs w
  obtain ⟨y,hy⟩ := hs (-Complex.I • w)
  refine ⟨x,y,?_⟩
  rw [hx,hy,map_smulₛₗ,map_neg,Complex.conj_I,neg_neg,smul_comm Complex.I (1/2 : ℂ),
    smul_add Complex.I,neg_smul,smul_neg Complex.I,smul_smul Complex.I Complex.I,
    smul_smul Complex.I Complex.I,Complex.I_mul_I]
  simp only [neg_one_smul,neg_neg]
  module

theorem complex_inner (x y : P.E) : ⟪j x,j y⟫_ℂ = (⟪x,y⟫_ℝ : ℂ) := by
  have hr := norm_add_sq (𝕜 := ℂ) (j x) (j y)
  rw [← hj.add,hj.norm,hj.norm,hj.norm,RCLike.re_eq_complex_re] at hr
  have hc := Θ.inner_eq (j x) (j y)
  rw [hj.fixed,hj.fixed] at hc
  have hd : conj (⟪j x,j y⟫_ℂ) = ⟪j x,j y⟫_ℂ :=
    (inner_conj_symm _ _).trans hc.symm
  apply Complex.ext
  · rw [Complex.ofReal_re]
    linarith only [hr,norm_add_sq_real x y]
  rw [Complex.ofReal_im]
  exact Complex.conj_eq_iff_im.mp hd

theorem pair_norm (x y : P.E) :
    ‖j x + Complex.I • j y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [norm_add_sq (𝕜 := ℂ),inner_smul_right,complex_inner hj,norm_smul,
    Complex.norm_I,one_mul,hj.norm,hj.norm,RCLike.re_eq_complex_re]
  simp

variable {A : P.E →L[ℝ] P.E} {B : H →L[ℂ] H} (he : ∀ x, j (A x) = B (j x))

include he

theorem complex_bound (ha : ‖A‖ ≤ 1) : ‖B‖ ≤ 1 := by
  refine B.opNorm_le_bound zero_le_one fun w => ?_
  obtain ⟨x,y,rfl⟩ := decompose hj w
  rw [map_add,map_smul,← he,← he,one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [pair_norm hj,pair_norm hj]
  have h (z) : ‖A z‖ ^ 2 ≤ ‖z‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((A.le_of_opNorm_le ha _).trans_eq (one_mul _)) _
  exact add_le_add (h x) (h y)

theorem complex_adjoint [CompleteSpace H] [CompleteSpace P.E] (x : P.E) :
    j (adjoint A x) = star B (j x) := by
  refine ext_inner_right ℂ fun w => ?_
  obtain ⟨u,v,rfl⟩ := decompose hj w
  rw [ContinuousLinearMap.star_eq_adjoint,adjoint_inner_left,map_add,map_smul,← he,← he,
    inner_add_right,inner_add_right,inner_smul_right,inner_smul_right,
    complex_inner hj,complex_inner hj,complex_inner hj,complex_inner hj,
    adjoint_inner_left,adjoint_inner_left]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Lift
end
