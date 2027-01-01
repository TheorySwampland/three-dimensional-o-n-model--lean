module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Complex
public import Mathlib.MeasureTheory.Function.Holder
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Holder
import Mathlib.Tactic.NormNum

/-! The real product of two fourth-moment sources takes values in L².
Their complex plane projection gives the measured magnetic norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward

open Critical MeasureTheory Filter
open Planar.Recovery.Plane (space project recordSpace)
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_twice zeroRecord)
open UniqueCFT.Entropy.Kosaki (complexVector complexVector_project complexVector_inner)
open scoped Topology ENNReal RealInnerProductSpace

variable {Q : FieldLaw 2}

scoped instance four_fact : Fact (1 ≤ (4:ℝ≥0∞)) := ⟨by norm_num⟩

abbrev Fourth (Q : FieldLaw 2) := Lp ℝ 4 Q.toMeasure

local instance : ENNReal.HolderTriple 4 4 2 := by
  norm_cast
  exact_mod_cast Selection.Reference.LocalTest.doubled 2

def multiply (Q : FieldLaw 2) : Fourth Q →L[ℝ] Fourth Q →L[ℝ] Lp ℝ 2 Q.toMeasure :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL Q.toMeasure 4 4 2

theorem multiply_ae (x y : Fourth Q) :
    ⇑(multiply Q x y) =ᵐ[Q.toMeasure] fun ω => x ω * y ω :=
  (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) x y

theorem multiply_norm (x y : Fourth Q) :
    ‖multiply Q x y‖ ≤ ‖x‖ * ‖y‖ := by
  have hu : eLpNorm (fun ω => x ω * y ω) 2 Q.toMeasure ≤
      eLpNorm x 4 Q.toMeasure * eLpNorm y 4 Q.toMeasure :=
    eLpNorm_smul_le_mul_eLpNorm (Lp.memLp x).aestronglyMeasurable (Lp.memLp y).aestronglyMeasurable
  rw [Lp.norm_def,eLpNorm_congr_ae (multiply_ae _ _),Lp.norm_def,Lp.norm_def,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.memLp x).eLpNorm_ne_top
    (Lp.memLp y).eLpNorm_ne_top) hu

theorem two_mem (x : Fourth Q) : MemLp x 2 Q.toMeasure :=
  (Lp.memLp x).mono_exponent (by norm_num)

def lower (Q : FieldLaw 2) : Fourth Q →ₗ[ℝ] Lp ℝ 2 Q.toMeasure where
  toFun x := (two_mem x).toLp _
  map_add' x y := by
    apply Lp.ext
    refine (MemLp.coeFn_toLp _).trans ?_
    refine (Lp.coeFn_add x y).trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
    exact (MemLp.coeFn_toLp _).symm.add (MemLp.coeFn_toLp _).symm
  map_smul' c x := by
    apply Lp.ext
    refine (MemLp.coeFn_toLp _).trans ?_
    refine (Lp.coeFn_smul c x).trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_smul c _).symm
    exact (two_mem x).coeFn_toLp.symm.mono fun ω hω => congrArg (c • ·) hω

theorem lower_ae (x : Fourth Q) :
    ⇑(lower Q x) =ᵐ[Q.toMeasure] ⇑x :=
  (two_mem x).coeFn_toLp

theorem lower_norm (x : Fourth Q) : ‖lower Q x‖ ≤ ‖x‖ := by
  rw [Lp.norm_def,eLpNorm_congr_ae (lower_ae _),Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp x).eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))

def wave (Q : FieldLaw 2) : Fourth Q →ₗ[ℝ] space Q :=
  ((project Q).restrictScalars ℝ).toLinearMap.comp
    ((Complex.ofRealCLM.compLpL 2 Q.toMeasure).toLinearMap.comp (lower Q))

theorem wave_norm (x : Fourth Q) :
    ‖wave Q x‖ = ‖(recordSpace Q).starProjection (lower Q x)‖ := by
  change ‖(lpMeas ℂ ℂ zeroRecord 2 Q.toMeasure).starProjection (complexVector (lower Q x))‖ = _
  rw [complexVector_project]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have he := complexVector_inner ((recordSpace Q).starProjection (lower Q x))
    ((recordSpace Q).starProjection (lower Q x))
  rw [real_inner_self_eq_norm_sq] at he
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm.trans (by rw [he]; rfl)

variable (hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)

def reflect (hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure) : Fourth Q →ₗᵢ[ℝ] Fourth Q :=
  Lp.compMeasurePreservingₗᵢ ℝ zeroMirror hr

theorem reflect_ae (x : Fourth Q) :
    ⇑(reflect hr x) =ᵐ[Q.toMeasure] ⇑x ∘ zeroMirror :=
  Lp.coeFn_compMeasurePreserving _ hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward
end
