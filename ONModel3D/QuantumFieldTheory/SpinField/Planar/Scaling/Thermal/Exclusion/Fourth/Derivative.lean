module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth.Plane
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Integration of the infinitesimal rotation at a single vertex
under the product of uniform circle measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open scoped Topology ComplexConjugate

variable {V : Type}

section Rotation

variable [DecidableEq V]

def rotation (x : V) (t : ℝ) : Config V := fun y => if y = x then Circle.exp t else 1

def Derives (x : V) (F G : Obs V) : Prop :=
  ∀ (z : Config V) (t : ℝ), HasDerivAt (fun s => F (rotation x s * z)) (G (rotation x t * z)) t

variable {x : V} {F G P Q : Obs V}

theorem Derives.one (x : V) : Derives x 1 0 :=
  fun _ t => hasDerivAt_const t _

theorem Derives.mul (h : Derives x F G) (k : Derives x P Q) :
    Derives x (F * P) (G * P + F * Q) :=
  fun z t => (h z t).mul (k z t)

theorem Derives.smul (h : Derives x F G) (r : ℝ) : Derives x (r • F) (r • G) :=
  fun z t => (h z t).const_mul (r : ℂ)

theorem Derives.turn (m : Bool) (c : Fin 2) (x : V) :
    Derives x (Fourth.turn m c x) (-leg m c x) := by
  intro z t
  simpa only [ContinuousMap.neg_apply, Fourth.turn, leg, ContinuousMap.coe_mk, Pi.mul_apply, rotation,
    ite_true] using tangent_deriv m c (z x) t

theorem Derives.leg (m : Bool) (c : Fin 2) (x y : V) :
    Derives x (Fourth.leg m c y) (if y = x then Fourth.turn m c x else 0) := by
  intro z t
  by_cases he : y = x
  · subst y
    simpa only [Fourth.turn, Fourth.leg, ContinuousMap.coe_mk, Pi.mul_apply, rotation,
      ite_true] using form_deriv m c (z x) t
  · simpa only [ite_eq_right he, Fourth.leg, ContinuousMap.coe_mk, Pi.mul_apply, rotation,
      one_mul, ContinuousMap.zero_apply] using (hasDerivAt_const t (form m c (z y)))

@[simp] theorem rotation_zero (x : V) : rotation x 0 = 1 := by
  funext y
  simp [rotation]

end Rotation

variable [Fintype V]

theorem integrable (F : Obs V) : Integrable F (XY.product V) :=
  F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

def mean : Obs V →ₗ[ℝ] ℝ where
  toFun F := (∫ z, F z ∂XY.product V).re
  map_add' F G := by
    simp only [ContinuousMap.add_apply, integral_add (integrable F) (integrable G), Complex.add_re]
  map_smul' r F := by
    simp only [ContinuousMap.smul_apply, integral_const_mul, RingHom.id_apply, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, smul_eq_mul]

theorem mean_eq (F : Obs V) : mean F = ∫ z, (F z).re ∂XY.product V :=
  (integral_re (integrable F)).symm

@[simp] theorem mean_one : mean (1 : Obs V) = 1 := by
  rw [mean_eq]
  simp

theorem Derives.zero [DecidableEq V] {x : V} {F G : Obs V} (h : Derives x F G) :
    mean G = 0 := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn G.continuous.continuousOn
  have hrot (t : ℝ) : Continuous fun z : Config V => rotation x t * z :=
    continuous_const.mul continuous_id
  have hi (t : ℝ) : Integrable (fun z => F (rotation x t * z)) (XY.product V) :=
    (F.continuous.comp (hrot t)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := XY.product V)
    (F := fun t z => F (rotation x t * z)) (F' := fun t z => G (rotation x t * z))
    (x₀ := (0:ℝ)) (bound := fun _ => C) Filter.univ_mem
    (.of_forall fun t => (F.continuous.comp (hrot t)).aestronglyMeasurable)
    (hi 0) (G.continuous.comp (hrot 0)).aestronglyMeasurable
    (.of_forall fun z t _ => hC _ (Set.mem_univ _)) (integrable_const _)
    (.of_forall fun z t _ => h z t)).2
  have hc : (fun t => ∫ z, F (rotation x t * z) ∂XY.product V) =
      fun _ => ∫ z, F z ∂XY.product V :=
    funext fun t => integral_mul_left_eq_self F (rotation x t)
  rw [hc] at hd
  have he := hd.unique (hasDerivAt_const (0:ℝ) _)
  change (∫ z, G z ∂XY.product V).re = 0
  simpa using congrArg Complex.re he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth
end
