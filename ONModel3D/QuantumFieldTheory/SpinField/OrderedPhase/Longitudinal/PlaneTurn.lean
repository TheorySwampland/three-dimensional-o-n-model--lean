module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Rotation
import Mathlib.Analysis.Calculus.MeanValue

/-! Rotate the same two spin coordinates at every vertex. All other
coordinates are fixed, including those used by the extra local weights.
The coefficients of an axis sum may have either sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.Infrared (planeGenerator_apply)
open Critical
open Critical.Charge (axisSum Residual)

variable {N : ℕ+} {T : Type} {p q k : Fin N}

def planeTurn (p q : Fin N) (t : ℝ) (η : T → Spin N) : T → Spin N :=
  fun u => rotateSpin ((Cut.generator p q).rotation t) (η u)

theorem continuous_planeTurn (p q : Fin N) (T : Type) :
    Continuous (Function.uncurry (planeTurn (T := T) p q)) := by
  refine continuous_pi fun u => ?_
  have h : Continuous fun z : ℝ × (T → Spin N) => (z.1,(z.2 u).val) :=
    continuous_fst.prodMk (continuous_subtypeVal.comp ((continuous_apply u).comp continuous_snd))
  exact ((Cut.generator p q).continuous_rotation.comp h).subtype_mk
    (fun z => (planeTurn p q z.1 z.2 u).property)

theorem planeTurn_zero (p q : Fin N) (η : T → Spin N) : planeTurn p q 0 η = η :=
  funext fun u => Subtype.ext ((Cut.generator p q).rotation_zero_apply (η u).val)

theorem planeTurn_other (hkp : k ≠ p) (hkq : k ≠ q) (t : ℝ) (η : T → Spin N) (u : T) :
    (planeTurn p q t η u).val k = (η u).val k := by
  let F (s : ℝ) := (planeTurn p q s η u).val k
  have hd (s : ℝ) : HasDerivAt F 0 s := by
    refine ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt s
      ((Cut.generator p q).hasDerivAt_rotation s (η u).val)).congr_deriv ?_
    change (Cut.generator p q).op (planeTurn p q s η u).val k = 0
    simp [Cut.generator,planeGenerator_apply,hkp,hkq]
  have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa only [F,planeTurn_zero] using he

variable [Fintype T]

theorem hasDerivAt_axisSum_first (hpq : p ≠ q) (h : T → ℝ) (t : ℝ) (η : T → Spin N) :
    HasDerivAt (fun s => axisSum p h (planeTurn p q s η)) (axisSum q h (planeTurn p q t η)) t := by
  let e : Residual p p := ⟨q,hpq.symm,hpq.symm⟩
  exact HasDerivAt.fun_sum (u := Finset.univ) fun u _ =>
    (Activation.transverse_deriv e u t η).const_mul (h u)

theorem hasDerivAt_axisSum_second (hpq : p ≠ q) (h : T → ℝ) (t : ℝ) (η : T → Spin N) :
    HasDerivAt (fun s => axisSum q h (planeTurn p q s η)) (-axisSum p h (planeTurn p q t η)) t := by
  let e : Residual p p := ⟨q,hpq.symm,hpq.symm⟩
  have hd (u : T) := (Activation.longitudinal_deriv e e u t η).const_mul (h u)
  simp only [ite_true,mul_neg] at hd
  exact (HasDerivAt.fun_sum (u := Finset.univ) (fun u _ => hd u)).congr_deriv
    (Finset.sum_neg_distrib (fun u => h u * (planeTurn p q t η u).val p))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
