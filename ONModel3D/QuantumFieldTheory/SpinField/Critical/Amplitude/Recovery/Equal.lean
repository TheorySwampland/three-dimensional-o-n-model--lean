module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Recovery.Joint

/-! Restore the two folded coordinates by square roots as in
continuity/resample.md. The formula remains continuous at zero
radius. The existing two-sign theorem then restores the spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Recovery

open MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Activation (Record pr continuous_pr measurable_pr)
open Replacement (Controlled)
open scoped Topology InnerProductSpace
open Replacement (positive continuous_positive height_abs height_other_upper)
open Sign (height upper)

variable {N : ℕ+} {i j : Fin N}

variable {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}

def coordinates (σ : SpinConfiguration N) (x : Site) (a : Fin N) : ℝ := (σ x).val a

theorem continuous_coordinates (N : ℕ+) : Continuous (coordinates (N := N)) :=
  continuous_pi fun x => continuous_pi fun a =>
    (EuclideanSpace.proj a).continuous.comp (continuous_subtypeVal.comp (continuous_apply x))

theorem injective_coordinates (N : ℕ+) : Function.Injective (coordinates (N := N)) := by
  intro σ τ he
  exact funext fun x => Subtype.ext (PiLp.ext (congrFun (congrFun he x)))

def restore (i j : Fin N) (r : Record i j × Values) (x : Site) (a : Fin N) : ℝ :=
  if hi : a = i then Real.sqrt (r.2 x).val else
  if hj : a = j then Real.sqrt (length r.1 x ^ 2 - (r.2 x).val) else
    (r.1 x).val ⟨a,hi,hj⟩

theorem continuous_restore (i j : Fin N) : Continuous (restore i j) := by
  refine continuous_pi fun x => continuous_pi fun a => ?_
  have hc : Continuous fun r : Record i j × Values => (r.2 x).val :=
    continuous_subtypeVal.comp ((continuous_apply x).comp continuous_snd)
  have hl : Continuous fun r : Record i j × Values => length r.1 x :=
    (continuous_apply _).comp ((continuous_length _ _).comp continuous_fst)
  by_cases hi : a = i
  · simp only [restore,dite_eq_left hi]
    exact Real.continuous_sqrt.comp hc
  by_cases hj : a = j
  · simp only [restore,dite_eq_right hi,dite_eq_left hj]
    exact Real.continuous_sqrt.comp ((hl.pow 2).sub hc)
  simp only [restore,dite_eq_right hi,dite_eq_right hj]
  exact (EuclideanSpace.proj (⟨a,hi,hj⟩ : Charge.Residual i j)).continuous.comp
    (continuous_subtypeVal.comp ((continuous_apply x).comp continuous_fst))

theorem restore_joint (h : i ≠ j) :
    coordinates ∘ (positive (axis i) ∘ positive (axis j)) = restore i j ∘ joint i j := by
  funext σ x a
  change (upper (axis i) (upper (axis j) (σ x))).val a = restore i j (joint i j σ) x a
  rw [← height_axis]
  by_cases hi : a = i
  · subst a
    rw [height_abs,height_other_upper (axis_orthogonal h),height_axis]
    simp only [restore,dite_true,joint,square,coordinate,Real.sqrt_sq_eq_abs]
  rw [height_other_upper (axis_orthogonal hi)]
  by_cases hj : a = j
  · subst a
    rw [height_abs,height_axis]
    have he : length (pr i j σ) x ^ 2 - (square i σ x).val = (square j σ x).val := by
      linarith only [sum_square h σ x]
    simp only [restore,dite_eq_right hi,dite_true,joint,he]
    exact (Real.sqrt_sq_eq_abs _).symm
  rw [height_other_upper (axis_orthogonal hj),height_axis]
  simp only [restore,dite_eq_right hi,dite_eq_right hj]
  rfl

theorem folded_eq (h : i ≠ j) (he : μ.toMeasure.map (joint i j) = ν.toMeasure.map (joint i j)) :
    μ.map (positive (axis i) ∘ positive (axis j)) =
      ν.map (positive (axis i) ∘ positive (axis j)) := by
  have hf := continuous_coordinates N
  have hg := continuous_restore i j
  have hu := (continuous_positive (axis i)).comp (continuous_positive (axis j))
  apply ProbabilityMeasure.toMeasure_injective
  apply (hf.isClosedEmbedding (injective_coordinates N)).measurableEmbedding.map_injective
  simp only [ProbabilityMeasure.toMeasure_map,Measure.map_map hf.measurable hu.measurable,
    restore_joint h,← Measure.map_map hg.measurable (continuous_joint i j).measurable,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Recovery

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}

theorem equal_of_saturated (h : i ≠ j) (hb : 0 < β) (hm : spontaneousMagnetization N β = 0)
    (hμ : Replacement.Controlled β μ) (hν : Replacement.Controlled β ν)
    (hsμ : Saturated i j β μ) (hsν : Saturated i j β ν)
    (hp : μ.toMeasure.map (Activation.pr i j) = ν.toMeasure.map (Activation.pr i j)) :
    μ = ν :=
  Replacement.equal_of_two hb hm hμ hν (axis_orthogonal h)
    (Recovery.folded_eq h (Recovery.joint_eq h hb hm hμ hν hsμ hsν hp))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude
end
