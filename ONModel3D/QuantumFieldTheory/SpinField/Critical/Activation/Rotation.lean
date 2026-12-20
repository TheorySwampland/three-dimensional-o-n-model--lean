module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutWard
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Moment

/-! Uniform rotation in the longitudinal and one transverse
axis for the Ward calculation of os/vector/activate.md. Use the
existing generator and compact integral variation theorem. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped ENNReal NNReal Topology
open Charge
open scoped InnerProductSpace
open Infrared

variable {N : ℕ+} {i j : Fin N}

variable {T : Type} (e : Residual i j)

def turn (r : ℝ) (η : PeriodicConfig N T) : PeriodicConfig N T :=
  fun u => rotateSpin ((Cut.generator i e.val).rotation r) (η u)

theorem continuous_turn (T : Type) : Continuous (Function.uncurry (turn (T := T) e)) := by
  apply continuous_pi
  intro u
  have h0 : Continuous fun z : ℝ × PeriodicConfig N T => (z.1,(z.2 u).val) :=
    continuous_fst.prodMk (continuous_subtypeVal.comp ((continuous_apply u).comp continuous_snd))
  exact ((Cut.generator i e.val).continuous_rotation.comp h0).subtype_mk
    (fun z => (turn e z.1 z.2 u).property)

theorem turn_zero (η : PeriodicConfig N T) : turn e 0 η = η := by
  funext u
  exact Subtype.ext ((Cut.generator i e.val).rotation_zero_apply (η u).val)

theorem turn_deriv (d : Fin N) (u : T) (r : ℝ) (η : PeriodicConfig N T) :
    HasDerivAt (fun t => component d u (turn e t η))
      ((Cut.generator i e.val).op (turn e r η u).val d) r :=
  (EuclideanSpace.proj (𝕜 := ℝ) d).hasFDerivAt.comp_hasDerivAt r
    ((Cut.generator i e.val).hasDerivAt_rotation r (η u).val)

theorem transverse_deriv (u : T) (r : ℝ) (η : PeriodicConfig N T) :
    HasDerivAt (fun t => component i u (turn e t η)) (component e.val u (turn e r η)) r :=
  (turn_deriv e i u r η).congr_deriv (Cut.generator_first e.property.1.symm _)

theorem longitudinal_deriv (d : Residual i j) (u : T) (r : ℝ) (η : PeriodicConfig N T) :
    HasDerivAt (fun t => component d.val u (turn e t η))
      (if d = e then -component i u (turn e r η) else 0) r := by
  refine (turn_deriv e d.val u r η).congr_deriv ?_
  by_cases hd : d = e
  · subst d
    simp [component,Cut.generator,planeGenerator_apply,EuclideanSpace.inner_single_left,
      e.property.1]
  · have h : d.val ≠ e.val := fun he => hd (Subtype.ext he)
    simp [Cut.generator,planeGenerator_apply,EuclideanSpace.inner_single_left,
      d.property.1,h,hd]

def Leg.speed (a : Leg T i j) : ℝ := if a.axis = e then -slope a.sign else 0

theorem Leg.speed_le (a : Leg T i j) : |a.speed e| ≤ 1 := by
  rw [Leg.speed]
  split
  · rw [abs_neg,abs_slope]; norm_num
  · norm_num

theorem Leg.deriv (a : Leg T i j) (r : ℝ) (η : PeriodicConfig N T) :
    HasDerivAt (fun t => a.value (turn e t η))
      (a.speed e * component i a.pos (turn e r η)) r := by
  refine (((longitudinal_deriv e a.axis a.pos r η).const_mul (slope a.sign)).const_add 1
    ).congr_deriv ?_
  by_cases hd : a.axis = e <;> simp [Leg.speed,hd]

variable [Fintype T]

theorem total_deriv (r : ℝ) (η : PeriodicConfig N T) :
    HasDerivAt (fun t => total e.val (turn e t η)) (-total i (turn e r η)) r := by
  have hx (u : T) := longitudinal_deriv e e u r η
  simp only [ite_true] at hx
  exact (HasDerivAt.fun_sum (u := Finset.univ) (fun u _ => hx u)).congr_deriv
    (Finset.sum_neg_distrib (fun u => component i u (turn e r η)))

variable [AddCommGroup T] (β : ℝ) (q : Site →+ T) (h : ℝ)

theorem fieldLaw_turn (F : PeriodicConfig N T → ℝ) (r : ℝ) :
    (∫ η, F (turn e r η) * Real.exp (h * (total e.val (turn e r η) - total e.val η))
      ∂(fieldLaw β q e.val h).toMeasure) = ∫ η, F η ∂(fieldLaw β q e.val h).toMeasure := by
  rw [integral_fieldLaw,integral_fieldLaw]
  have he (η : PeriodicConfig N T) :
      F (turn e r η) * Real.exp (h * (total e.val (turn e r η) - total e.val η)) *
        Real.exp (h * total e.val η) = F (turn e r η) * Real.exp (h * total e.val (turn e r η)) := by
    rw [mul_assoc,← Real.exp_add,mul_sub,sub_add_cancel]
  simp only [he]
  exact congrArg (· / fieldFactor β q e.val h)
    (integral_torusLaw_rotate β q ((Cut.generator i e.val).rotation r)
      (fun η => F η * Real.exp (h * total e.val η)))

theorem field_variation {F G : PeriodicConfig N T → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hd : ∀ t η, HasDerivAt (fun r => F (turn e r η)) (G (turn e t η)) t) :
    avg β q (homogeneous T e h) G =
      h * avg β q (homogeneous T e h) (fun η => F η * total i η) := by
  rw [avg_homogeneous,avg_homogeneous]
  exact integral_variation (continuous_turn e T) (turn_zero e) hF hG
    (continuous_total _ _) (continuous_total _ _) hd (total_deriv e) (fieldLaw_turn e β q h F)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
end
