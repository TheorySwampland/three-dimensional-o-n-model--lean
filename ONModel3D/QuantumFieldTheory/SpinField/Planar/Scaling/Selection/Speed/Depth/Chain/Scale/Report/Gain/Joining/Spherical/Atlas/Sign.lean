module

public import ONModel3D.QuantumFieldTheory.SpinField.Definition.Scaling
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Observation.Readout
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The inverse testing matrix transfers the parity of each outer
word to its dual bounded reading, even for mixed inner lists. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open Critical.Interaction (OrthogonalLaw)
open scoped RealInnerProductSpace Topology Classical

open MeasureTheory Reference.Observation
variable {I : Type} [Fintype I] {Q : FieldLaw 2}

def character (u : List (SpinTest 2)) : ℝ := (-1)^u.length

theorem word_negative (ε : ℝ) (u : List (SpinTest 2)) (ω : Field 2) :
    word ε u (-ω) = character u * word ε u ω := by
  induction u with
  | nil => simp [word,character]
  | cons f u ih =>
    change sine ε ((-ω) f) * word ε u (-ω) =
      character (f :: u) * (sine ε (ω f) * word ε u ω)
    rw [ih]
    simp only [sine,_root_.neg_apply,mul_neg,Real.sinc_neg,character,
      List.length_cons,pow_succ]
    ring

theorem moment_sign (ho : OrthogonalLaw Q) (ε : ℝ) (u v : List (SpinTest 2)) :
    character u * moment Q u v ε = moment Q u v ε * character v := by
  let U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2 := LinearIsometryEquiv.neg ℝ
  let R : SpinTest 2 →L[ℝ] SpinTest 2 :=
    SchwartzMap.postcompCLM U.toContinuousLinearEquiv.toContinuousLinearMap
  have hR : Continuous (fun ω : Field 2 => ω.comp R) := (R.precomp ℝ).continuous
  have hmap : Q.map (fun ω => ω.comp R) = Q := ho U
  have he (ω : Field 2) : ω.comp R = -ω := by
    apply ContinuousLinearMap.ext
    intro f
    rw [ContinuousLinearMap.comp_apply,show R f = -f from SchwartzMap.ext fun _ => rfl,map_neg]
    rfl
  have hh := integral_map (μ := Q.toMeasure) hR.measurable.aemeasurable
    ((continuous_word 0 u).mul (continuous_word ε v)).aestronglyMeasurable
  rw [← ProbabilityMeasure.toMeasure_map,hmap] at hh
  have hu : character u * character u = 1 := by
    rw [character,← mul_pow,neg_mul_neg,one_mul,one_pow]
  simp only [Pi.mul_apply] at hh
  unfold moment
  conv_lhs => rw [hh]
  rw [← integral_const_mul,← integral_mul_const]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  dsimp only
  rw [he,word_negative,word_negative]
  linear_combination word 0 u ω * (character v * word ε v ω) * hu

variable [DecidableEq I] (u v : I → List (SpinTest 2)) (ε : ℝ)

theorem inverse_sign (ho : OrthogonalLaw Q) (h : IsUnit (matrix Q u v ε).det) (i j : I) :
    (matrix Q u v ε)⁻¹ i j * character (u j) =
      character (v i) * (matrix Q u v ε)⁻¹ i j := by
  let M := matrix Q u v ε
  let A := Matrix.diagonal fun j => character (u j)
  let B := Matrix.diagonal fun j => character (v j)
  have hm : A * M = M * B := by
    ext i j
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
    exact moment_sign ho ε (u i) (v j)
  have hi : M⁻¹ * A = B * M⁻¹ := by
    calc
      _ = M⁻¹ * (A * M) * M⁻¹ := by rw [← mul_assoc,mul_assoc _ M,M.mul_nonsing_inv h,mul_one]
      _ = _ := by rw [hm,← mul_assoc,M.nonsing_inv_mul h,one_mul]
  have hu := congrArg (fun Z : Matrix I I ℝ => Z i j) hi
  simpa only [A,B,Matrix.diagonal_mul,Matrix.mul_diagonal] using hu

theorem dual_negative (ho : OrthogonalLaw Q) (h : IsUnit (matrix Q u v ε).det)
    (j : I) (ω : Field 2) :
    dual Q u v ε j (-ω) = character (u j) * dual Q u v ε j ω := by
  unfold dual
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [word_negative,← mul_assoc,mul_comm _ (character (v i)),← inverse_sign u v ε ho h]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
