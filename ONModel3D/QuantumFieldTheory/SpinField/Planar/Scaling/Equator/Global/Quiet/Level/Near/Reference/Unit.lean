module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Perturb.Normalized
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Balance.Regular
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Linear.Residual
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-! A unit vector produced in the commutant can be replaced by
one with the same state and a positive preparing operator. Adding
a positive scalar to that operator gives cyclic separating vectors. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Reference

open Filter Set UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (expect expect_apply)
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open NormedSpace (normalize norm_normalize)
open scoped ComplexOrder Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω x y : H} {Y : H →L[ℂ] H}

theorem positive (hY : Y ∈ M.commutant) (Ω : H) :
    ∃ Z ∈ M.commutant, 0 ≤ Z ∧ ‖Z Ω‖ = ‖Y Ω‖ ∧
      ∀ a ∈ M, expect (Z Ω) a = expect (Y Ω) a := by
  let D := star Y * Y
  let Z := CFC.sqrt D
  have hm : D ∈ M.commutant := mul_mem (star_mem hY) hY
  have hZ : Z ∈ M.commutant := by
    refine VonNeumannAlgebra.mem_commutant_iff.mpr fun a ha => ?_
    have hc : Commute a D := VonNeumannAlgebra.mem_commutant_iff.mp hm _ ha
    exact (hc.symm.cfcₙ_nnreal NNReal.sqrt).symm.eq
  have he : star Z * Z = D := by
    rw [show Z = CFC.sqrt D from rfl,(CFC.sqrt_nonneg D).isSelfAdjoint.star_eq]
    exact CFC.sqrt_mul_sqrt_self D (star_mul_self_nonneg Y)
  have hh (a) (ha : a ∈ M) : expect (Z Ω) a = expect (Y Ω) a := by
    rw [Corner.Linear.functional hZ ha,Corner.Linear.functional hY ha,he]
  refine ⟨Z,hZ,CFC.sqrt_nonneg _,?_,hh⟩
  have hi := congrArg Complex.re (hh 1 (one_mem _))
  rw [expect_apply,expect_apply,one_apply_eq_self,one_apply_eq_self,
    show (⟪Z Ω,Z Ω⟫_ℂ).re = ‖Z Ω‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) _,
    show (⟪Y Ω,Y Ω⟫_ℂ).re = ‖Y Ω‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) _] at hi
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hi

theorem same_relative (h : ∀ a ∈ M, expect x a = expect y a) (Ω : H) :
    relative M (expect x) (expect Ω) = relative M (expect y) (expect Ω) := by
  have he : score M (expect x) (expect Ω) = score M (expect y) (expect Ω) := by
    funext t
    unfold score
    apply iSup_congr
    intro a
    rw [h _ a.property,h _ (mul_mem (star_mem a.property) a.property)]
  rw [relative,relative,he]

theorem cyclic_add (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω)
    (hY : Y ∈ M.commutant) (hy : 0 ≤ Y) {t : ℝ} (ht : 0 < t) :
    Cyclic M (t • Ω + Y Ω) ∧ Cyclic M.commutant (t • Ω + Y Ω) := by
  let a := algebraMap ℝ (H →L[ℂ] H) t + Y
  have ha : a ∈ M.commutant := by
    unfold a
    rw [Algebra.algebraMap_eq_smul_one,← Complex.coe_smul]
    exact add_mem (M.commutant.toStarSubalgebra.smul_mem (one_mem _) (t : ℂ)) hY
  have hu : IsUnit a := ((isStrictlyPositive_algebraMap ht).add_nonneg hy).isUnit
  let w := (↑hu.unit⁻¹ : H →L[ℂ] H)
  have hl : w * a = 1 := hu.unit.inv_mul
  have hr : a * w = 1 := hu.unit.mul_inv
  have hw : w ∈ M.commutant := by
    refine VonNeumannAlgebra.mem_commutant_iff.mpr fun b hb => ?_
    apply hu.mul_right_cancel
    rw [mul_assoc,hl,mul_one,mul_assoc,VonNeumannAlgebra.mem_commutant_iff.mp ha b hb,
      ← mul_assoc,hl,one_mul]
  rw [show t • Ω + Y Ω = a Ω by
    unfold a
    rw [Algebra.algebraMap_eq_smul_one,add_apply,_root_.smul_apply,one_apply_eq_self]]
  constructor
  · have hs : Function.Surjective a := fun z => ⟨w z,DFunLike.congr_fun hr z⟩
    intro z
    refine closure_mono ?_ (hs.denseRange.comp h a.continuous z)
    rintro _ ⟨b,rfl⟩
    exact ⟨b,DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp ha _ b.property) Ω⟩
  · intro z
    refine closure_mono ?_ (h' z)
    rintro _ ⟨b,rfl⟩
    refine ⟨⟨b.val * w,mul_mem b.property hw⟩,?_⟩
    change b.val (w (a Ω)) = b.val Ω
    rw [show w (a Ω) = Ω from DFunLike.congr_fun hl Ω]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Reference
end
