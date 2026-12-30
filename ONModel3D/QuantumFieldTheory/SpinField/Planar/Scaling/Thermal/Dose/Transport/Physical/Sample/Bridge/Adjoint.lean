module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Plane.Return
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Scalar
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Contraction
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Transmission adjoints place planar probes on the radial side. Their
Gram form uses only inversion and three positive times. A radial step
on the test side acts by an affine change of variables. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Motion)
open Selection.Threshold (Fiber level)
open MeasureTheory
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {Ω : H}
    {J C : Conjugation H} {l : UniqueCFT.Geometry.Wedge.Flow (Motion H)} {p : ℝ → H →L[ℂ] H} {K m : H →L[ℂ] H}


open Real (exp log)
open Set

variable (S : Stage M D P Ω J C l p)
    (h : Heated M D P C (unitRadial J l p) m) (I : Submodule ℂ H) (hI : IsClosed (I : Set H))

local notation "F" => fiber h I hI
local notation "V" => value h I hI
local notation "G" => motion S h I hI
local notation "D" => transmit S h I hI

theorem transmit_apply (x) : V (D x) =
    p 9 (l (log 2) (J.push (p 1) (V x))) := by
  rw [value_transmit,value_terminal,mul_one]

theorem transmit_adjoint (x) : V ((D).adjoint x) =
    J.push (p 1) (l (-log 2) (p 9 (V x))) := by
  let Z := (p 9).comp ((shifted l (log 2)).comp (J.push (p 1)))
  rw [value_adjoint h I hI (A := Z) (transmit_apply S h I hI)]
  refine ext_inner_right ℂ fun z => ?_
  rw [Z.adjoint_inner_left]
  change ⟪V x,p 9 (l (log 2) (J.push (p 1) z))⟫_ℂ = _
  rw [S.heats.symmetric _ (by norm_num),← S.heats.push_symmetric zero_le_one,
    ← (l (log 2)).inner_map_map (l (-log 2) _),Heats.dilate_add,add_neg_cancel,l.zero]
  rfl

theorem transmit_product (x) : V (D ((D).adjoint x)) =
    p 9 (J.push (p 1) (p 9 (V x))) := by
  rw [transmit_apply,transmit_adjoint,S.heats.push_add zero_le_one zero_le_one,
    S.heats.down _ (by norm_num),Real.exp_neg,Real.exp_log (by norm_num),
    show (2:ℝ)⁻¹ * (1+1) = 1 by norm_num,Heats.dilate_add,add_neg_cancel,l.zero]
  rfl

theorem transmit_gram (x y) :
    ⟪(D).adjoint x,(D).adjoint y⟫_ℝ =
      (⟪J.act (p 9 (V x)),p 1 (J.act (p 9 (V y)))⟫_ℂ).re := by
  rw [ContinuousLinearMap.adjoint_inner_left,value_inner,transmit_product,
    S.heats.symmetric _ (by norm_num),J.push_apply]
  conv_lhs => rw [← J.twice (p 9 (V x)),J.inner_eq]
  exact inner_re_symm (𝕜 := ℂ) _ _

theorem transmit_affine {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) (x) :
    p 9 (l (log 2) (J.push (p 1) (radial J l p r (V x)))) =
      p (10-10*r) (l (log r) (V (D x))) := by
  have h₁ := S.heats.propagate hr one_pos (V x)
  rw [one_mul,mul_one,mul_one] at h₁
  have h₂ : 0 ≤ 1-r := sub_nonneg.mpr hr.2
  have h₃ : 0 ≤ 10-10*r := by linarith
  have h₀ := hr.1
  rw [← h₁,transmit_apply,S.heats.scale _ _ (by norm_num),Real.exp_log h₀,
    Heats.dilate_add,← Real.log_mul h₀.ne' (by norm_num),mul_comm r 2,
    ← S.heats.add _ _ (by norm_num) h₂,← S.heats.add _ _ h₃ (by positivity),
    show 9 + (1-r) = 10-10*r+r*9 by ring]

theorem transmit_step {x y}
    (he : V y = l (-log (exp (-1))) (p (10-10*exp (-1)) (V x))) :
    (F).heat ((D).adjoint x) = (D).adjoint y := by
  have hr : exp (-1) ∈ Ioc (0:ℝ) 1 := ⟨unit_mem.1,unit_mem.2.le⟩
  refine ext_inner_left ℝ fun z => ?_
  change ⟪z,(F).heat.toLinearMap ((D).adjoint x)⟫_ℝ = _
  rw [← (F).symmetric,ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_right,
    value_inner,value_inner,transmit_apply,value_heat]
  change (⟪p 9 (l (log 2) (J.push (p 1) (radial J l p (exp (-1)) (V z)))),V x⟫_ℂ).re = _
  rw [transmit_affine S h I hI hr,
    ← S.heats.symmetric _ (show 0 ≤ 10-10*exp (-1) by linarith [hr.2]),he,
    ← (l (log (exp (-1)))).inner_map_map (V (D z)),Heats.dilate_add,add_neg_cancel,l.zero]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample
end
