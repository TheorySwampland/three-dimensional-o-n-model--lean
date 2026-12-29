module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Pressure.Cumulant
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Pressure.Cumulant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Signed compact perturbations are expanded multilinearly. The
tilt is positive, but the insertions can have either sign. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Taylor

open Critical NonGaussian MeasureTheory Set
open Collision (Window)
open Probe (mean covariance cumulant rawMoment partition field)

variable {Q : FieldLaw 2} {q f g k : RealTest} {R A B C : ℝ}

private theorem reading_integrable (hr : FirstZero.RegularLaw Q) (hq : Window q)
    (l : List RealTest) :
    Integrable (fun ω => (l.map (fun f => field f ω)).prod * Real.exp (field q ω))
      Q.toMeasure := by
  have he := (Probe.field_gaussian hr hq (le_max_left 0 _) (le_max_right _ _) 2).1
  have hh := Probe.integrable_product_sq hr l
  refine (hh.add he).mono' ((Probe.continuous_product l).mul
    (Probe.continuous_field q).rexp).aestronglyMeasurable (.of_forall fun ω => ?_)
  simp only [Pi.add_apply,Real.norm_eq_abs,abs_mul,Real.abs_exp,two_mul,Real.exp_add]
  let x := (l.map (fun f => field f ω)).prod
  let y := Real.exp (field q ω)
  change |x| * y ≤ x^2 + y*y
  nlinarith only [sq_nonneg (|x|-y),sq_abs x,sq_nonneg x,sq_nonneg y]

theorem raw_linear (hr : FirstZero.RegularLaw Q) (hq : Window q) (l : List RealTest) :
    IsLinearMap ℝ (fun x => rawMoment Q q (x::l)) := by
  constructor
  · intro f g
    have h := integral_add (reading_integrable hr hq (f::l)) (reading_integrable hr hq (g::l))
    simp only [List.map_cons,List.prod_cons] at h
    simp only [rawMoment,List.map_cons,List.prod_cons,Probe.field_add,add_mul,h,add_div]
  · intro c f
    simp only [rawMoment,List.map_cons,List.prod_cons,Probe.field_smul,mul_assoc,
      integral_const_mul,smul_eq_mul,mul_div_assoc]

theorem mean_linear (hr : FirstZero.RegularLaw Q) (hq : Window q) :
    IsLinearMap ℝ (mean Q q) := by
  have he : mean Q q = fun f => rawMoment Q q [f] := by
    funext f
    simp [mean,rawMoment]
  rw [he]
  exact raw_linear hr hq []

theorem covariance_left (hr : FirstZero.RegularLaw Q) (hq : Window q) (g : RealTest) :
    IsLinearMap ℝ (fun x => covariance Q q x g) := by
  have hm := mean_linear hr hq
  have hp := raw_linear hr hq [g]
  constructor
  · intro f k
    simp only [Probe.covariance_eq_rawMoment,hp.map_add,hm.map_add]
    ring
  · intro c f
    simp only [Probe.covariance_eq_rawMoment,hp.map_smul,hm.map_smul,smul_eq_mul]
    ring

theorem covariance_right (hr : FirstZero.RegularLaw Q) (hq : Window q) (f : RealTest) :
    IsLinearMap ℝ (covariance Q q f) := by
  rw [show covariance Q q f = fun x => covariance Q q x f from
    funext (fun x => Probe.covariance_comm Q q f x)]
  exact covariance_left hr hq f

theorem cumulant_first (hr : FirstZero.RegularLaw Q) (hq : Window q) (g k : RealTest) :
    IsLinearMap ℝ (fun x => cumulant Q q x g k) := by
  have hm := mean_linear hr hq
  have h₁ := raw_linear hr hq [g]
  have h₂ := raw_linear hr hq [k]
  have h₃ := raw_linear hr hq [g,k]
  constructor
  · intro f x
    simp only [cumulant,h₁.map_add,h₂.map_add,h₃.map_add,hm.map_add]
    ring
  · intro c x
    simp only [cumulant,h₁.map_smul,h₂.map_smul,h₃.map_smul,hm.map_smul,smul_eq_mul]
    ring

theorem cyclic (Q : FieldLaw 2) (q f g k : RealTest) :
    cumulant Q q f g k = cumulant Q q g k f := by
  have h₁ : rawMoment Q q [f,g,k] = rawMoment Q q [g,k,f] :=
    Probe.rawMoment_perm _ _ (List.perm_append_comm (l₁ := [f]) (l₂ := [g,k]))
  have h₂ (x) : rawMoment Q q [f,x] = rawMoment Q q [x,f] :=
    Probe.rawMoment_perm _ _ (List.perm_append_comm (l₁ := [f]) (l₂ := [x]))
  rw [cumulant,cumulant,h₁,h₂ k,h₂ g]
  ring

theorem cumulant_second (hr : FirstZero.RegularLaw Q) (hq : Window q) (f k : RealTest) :
    IsLinearMap ℝ (fun x => cumulant Q q f x k) := by
  rw [show (fun x => cumulant Q q f x k) = fun x => cumulant Q q x k f from
    funext (fun x => cyclic Q q f x k)]
  exact cumulant_first hr hq k f

theorem cumulant_third (hr : FirstZero.RegularLaw Q) (hq : Window q) (f g : RealTest) :
    IsLinearMap ℝ (cumulant Q q f g) := by
  rw [show cumulant Q q f g = fun x => cumulant Q q x f g from
    funext (fun x => (cyclic Q q x f g).symm)]
  exact cumulant_first hr hq f g

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Taylor
