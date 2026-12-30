module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Order
import Mathlib.Tactic.Module

/-! A bounded real operator on the physical fiber has a unique complex extension.
The extension agrees with the adjoint on the real vectors. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Motion)
open Selection.Threshold (Fiber level)
open MeasureTheory
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {Ω : H}
    {J C : Conjugation H} {l : UniqueCFT.Geometry.Wedge.Flow (Motion H)} {p : ℝ → H →L[ℂ] H} {K m : H →L[ℂ] H}


variable (h : Heated M D P C K m) (I : Submodule ℂ H) (hI : IsClosed (I : Set H))

local notation "F" => fiber h I hI
local notation "V" => value h I hI

theorem value_split (x : H) : ∃ y z, x = V y + Complex.I • V z := by
  have hu : C.act ((1/2:ℂ) • (x + C.act x)) = (1/2:ℂ) • (x + C.act x) := by
    rw [map_smulₛₗ,map_add,C.twice,add_comm,map_div₀,map_one,map_ofNat]
  have hv : C.act ((-Complex.I/2) • (x - C.act x)) = (-Complex.I/2) • (x - C.act x) := by
    rw [map_smulₛₗ,map_sub,C.twice,map_div₀,map_neg,Complex.conj_I,map_ofNat]
    module
  obtain ⟨y,hy⟩ := value_onto h I hI hu
  obtain ⟨z,hz⟩ := value_onto h I hI hv
  refine ⟨y,z,?_⟩
  rw [hy,hz,smul_smul,show Complex.I * (-Complex.I/2) = (1/2:ℂ) by
    rw [← mul_div_assoc,mul_neg,Complex.I_mul_I,neg_neg]]
  module

theorem value_ext {A B : H →L[ℂ] H} (he : ∀ x, A (V x) = B (V x)) : A = B := by
  refine ContinuousLinearMap.ext fun x => ?_
  obtain ⟨y,z,rfl⟩ := value_split h I hI x
  rw [map_add,map_add,map_smul,map_smul,he,he]

def value_embedding : (F).E →ₗᵢ[ℝ] H where
  toFun := V
  map_add' := value_add h I hI
  map_smul' c x := (value_smul h I hI c x).trans (Complex.coe_smul _ _)
  norm_map' := value_norm h I hI

theorem scalar_extension (X : (F).E →L[ℝ] (F).E) :
    ∃ A : H →L[ℂ] H, ∀ x, V (X x) = A (V x) := by
  let : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  let j := (value_embedding h I hI).toContinuousLinearMap
  have hj (x) : j.adjoint (V x) = x := by
    refine ext_inner_right ℝ fun y => ?_
    rw [j.adjoint_inner_left]
    exact (value_inner h I hI x y).symm
  have hz (x) : j.adjoint (Complex.I • V x) = 0 := by
    refine ext_inner_left ℝ fun y => ?_
    rw [j.adjoint_inner_right,inner_zero_right]
    change (⟪V y,Complex.I • V x⟫_ℂ).re = 0
    rw [inner_smul_right,Complex.I_mul_re,inner_fixed (value_real h I hI y) (value_real h I hI x),neg_zero]
  let T := j.comp (X.comp j.adjoint)
  let A : H →L[ℝ] H := T - Complex.I • T.comp (Complex.I • ContinuousLinearMap.id ℝ H)
  have ha (x : H) : A x = T x - Complex.I • T (Complex.I • x) := rfl
  have hi (x : H) : A (Complex.I • x) = Complex.I • A x := by
    rw [ha,ha,smul_smul,Complex.I_mul_I,neg_one_smul,map_neg,smul_neg,
      smul_sub,smul_smul,Complex.I_mul_I,neg_one_smul,sub_neg_eq_add,sub_neg_eq_add,add_comm]
  let L : H →L[ℂ] H := {
    toFun := A
    map_add' := map_add A
    map_smul' := by
      intro c x
      change A (c • x) = c • A x
      rw [← Complex.re_add_im c,add_smul,add_smul,Complex.coe_smul,Complex.coe_smul,
        mul_smul,mul_smul,Complex.coe_smul,Complex.coe_smul,map_add,map_smul,map_smul,hi]
    cont := A.continuous }
  refine ⟨L,fun x => ?_⟩
  change V (X x) = A (V x)
  rw [ha]
  change V (X x) = j (X (j.adjoint (V x))) - Complex.I • j (X (j.adjoint (Complex.I • V x)))
  rw [hj,hz,map_zero,map_zero,smul_zero,sub_zero]
  rfl

theorem value_adjoint {X : (F).E →L[ℝ] (F).E} {A : H →L[ℂ] H} (he : ∀ x, V (X x) = A (V x))
    (x) : V (X.adjoint x) = A.adjoint (V x) := by
  have ht (y) : ⟪V (X.adjoint x),V y⟫_ℂ = ⟪A.adjoint (V x),V y⟫_ℂ := by
    rw [A.adjoint_inner_left,← he]
    refine Complex.ext ?_ ?_
    · rw [← value_inner,← value_inner,X.adjoint_inner_left]
    · rw [inner_fixed (value_real h I hI _) (value_real h I hI _),
        inner_fixed (value_real h I hI _) (value_real h I hI _)]
  refine ext_inner_right ℂ fun z => ?_
  obtain ⟨u,v,rfl⟩ := value_split h I hI z
  rw [inner_add_right,inner_add_right,inner_smul_right,inner_smul_right,ht,ht]

theorem lift_norm (A : H →L[ℂ] H) (ha : ∀ x, C.act (A x) = A (C.act x)) :
    ‖lift h I hI A ha‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  rw [← value_norm,← value_norm h I hI x,value_lift]
  exact A.le_opNorm _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
end
