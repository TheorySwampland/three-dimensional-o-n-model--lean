module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interpolation.Lift
import Mathlib.Tactic.Ring

/-! The posterior on a single ray has the expected scalar homogeneity.
The integrated posterior therefore contributes a divided power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interpolation

open Filter Finset Module Reference Reference.Action Reference.Action.Series MvPowerSeries
open Reference.Substitution (mon)
open Axis (pull line line_zero terms mem_terms term_pull monomial_line)
open scoped Classical Topology

variable {n m k : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E]


open Critical Meet.Reading Meet.Reading.Orbit
open Meet.Restart.Layer (unitTest average)
open Letter.Packet.Field (Model)
open Letter
open LocalTest (Predicts weight_box)
open Axis (State Test Potential Law Kernel)
open Posterior (ray ray_zero ray_term single_apply)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} (v : Model Q Δ m A)
    (T : Axis.Kernel v) (hT : ∀ x hx, Predicts (weight_box v.estimates x hx) cubes.box (T x))


open Center.Quadrature (integrate moment)
open Axis (term_pull)

def response (x : Axis.State v) (k : ℕ) :=
  T (ray (v.U.I v.fixed x)) (Finsupp.single () k)

theorem mono_var (t : ℝ) (d : Unit →₀ ℕ) :
    d.prod (fun i j => line (fun _ => t) i ^ j) =
      C (t^(d ())) * X () ^ d () := by
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [line,mul_pow]

theorem variable_sum (E : Type) [AddCommGroup E] [Module ℝ E]
    (w : (Unit →₀ ℕ) → E) (t : ℝ) (k : ℕ) :
    (∑ d ∈ terms Unit k,
      coeff (Finsupp.single () k) (d.prod fun i j => line (fun _ => t) i ^ j) • w d) =
      t^k • w (Finsupp.single () k) := by
  simp only [mono_var,coeff_C_mul,coeff_X_pow]
  rw [sum_eq_single_of_mem (Finsupp.single () k) (mem_terms.mpr (by rw [Finsupp.degree_single]))]
  · rw [Finsupp.single_eq_same,ite_eq_left rfl,mul_one]
  intro d _ hd
  rw [single_apply,ite_eq_right hd.symm,mul_zero,zero_smul]

theorem line_scale (x : E) (t : ℝ) :
    pull (line (fun _ => t)) (ray x) = Center.scale t (ray x) := by
  apply Series.ext
  intro d
  rw [← single_apply d,term_pull,Finsupp.degree_single,variable_sum,Center.scale,
    term_linear,LinearMap.smul_apply,LinearMap.id_apply,ray_term]
  split
  · rename_i h
    rw [h,pow_one]
  simp

include hT

theorem scaled (x f : Axis.Test v) (k : ℕ) (t : ℝ) :
    T (Center.scale t (ray x)) (Finsupp.single () k) f =
      t^k • T (ray x) (Finsupp.single () k) f := by
  have hp := covers v T hT
  have h := Axis.kernel hp hp (line_zero (fun _ => t)) (ray_zero x)
    (Finsupp.single () k) f
  rw [Finsupp.degree_single,line_scale,variable_sum _ (fun d => T (ray x) d f)] at h
  exact h.symm

theorem integrated (x f : Axis.Test v) (k : ℕ) :
    Center.average T (ray x) (Finsupp.single () k) f =
      ((k:ℝ)+1)⁻¹ • T (ray x) (Finsupp.single () k) f := by
  rw [Center.average,Finsupp.degree_single]
  simp only [integrate,LinearMap.sum_apply,
    LinearMap.smul_apply,scaled v T hT,smul_smul,← sum_smul,moment k k le_rfl]

theorem response_zero (x : Axis.State v) : response v T x 0 = LocalTest.reverse v.estimates := by
  rw [response,Finsupp.single_zero]
  exact (LocalTest.predicts (covers v T hT)).initial _ (ray_zero _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interpolation
end
