module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Mixed.Work
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Integrability of the physical endpoint across a label band.
The comparison uses the same power budget for both openings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Mixed

open Filter MeasureTheory Real Set StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open UniqueCFT.Selection.WingMotion (freeSlope)
open NonGaussian (betaChi)
open Plane (entropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p x b t u : ℝ}

def toll (S : Finset Sweep.Site → ℝ) (x t u z : ℝ) :=
  2 * bill S x t u (2*z) + bill S x t u z

theorem toll_bound (hν : IsFreeBoundaryState betaChi ν) (hp : p ∈ Ioc (0:ℝ) (1/384))
    (hx : exp x ≤ 1/16) (htu : t ≤ u) :
    IntegrableOn (toll (entropy ν) x t u) (Icc (1/32:ℝ) (1/16)) ∧
    (∫ z in Icc (1/32:ℝ) (1/16), toll (entropy ν) x t u z) ≤
      3 * ((∫ s in t..u, budget (entropy ν) p x s)/p) := by
  have hh := bill_ratio hν hp hx htu (c := 1) (by norm_num)
  simp only [one_mul] at hh
  have hj := bill_ratio hν hp hx htu (c := 2) (by norm_num)
  refine ⟨(hj.1.const_mul 2).add hh.1,?_⟩
  unfold toll
  rw [integral_add (hj.1.const_mul 2) hh.1,integral_const_mul]
  linarith only [hh.2,hj.2]

theorem label {z : ℝ} (hz : z ∈ Icc (1/32:ℝ) (1/16)) (x : ℝ) :
    exp x*z ∈ Icc (exp x/32) (exp x/16) := by
  have h := mul_le_mul_of_nonneg_left hz.1 (exp_pos x).le
  have g := mul_le_mul_of_nonneg_left hz.2 (exp_pos x).le
  rw [mul_one_div] at h g
  exact ⟨h,g⟩

def fee (S : Finset Sweep.Site → ℝ) (p x t u : ℝ) :=
  3*price p * budget S p x t + 3*price p * (∫ s in t..u, budget S p x s)

theorem read_le (hν : IsFreeBoundaryState betaChi ν) (hp : p ∈ Ioc (0:ℝ) (1/384))
    (hx : exp x ≤ 1/16) (htu : t ≤ u) {z : ℝ} (hz : z ∈ Icc (1/32:ℝ) (1/16)) :
    |Radial.endpoint (entropy ν) (exp x*z) t u - profile (entropy ν) p (t,x)| ≤
      fee (entropy ν) p x t u + price p * toll (entropy ν) x t u z := by
  obtain ⟨h₁,h₂⟩ := twice (label hz x)
  have h := endpoint hν hp hx (label hz x) htu
  rw [intervalIntegral.integral_add ((price_integrable hν (valid hx h₂) t u).const_mul 2)
    (price_integrable hν (valid hx h₁) t u), intervalIntegral.integral_const_mul,
    mul_left_comm (2:ℝ) (exp x)] at h
  exact h

theorem endpoint_integrable (hν : IsFreeBoundaryState betaChi ν) (hp : p ∈ Ioc (0:ℝ) (1/384))
    (hx : exp x ≤ 1/16) (htu : t ≤ u) :
    IntegrableOn (fun z => |Radial.endpoint (entropy ν) (exp x*z) t u -
      profile (entropy ν) p (t,x)|) (Icc (1/32:ℝ) (1/16)) := by
  have h := (Radial.measurable (Plane.strip hν)).comp
    (show Measurable (fun z : ℝ => ((t,u),exp x*z)) by fun_prop)
  have hm : Measurable (fun z => Radial.endpoint (entropy ν) (exp x*z) t u) := by
    simpa only [Function.comp_def] using h
  have hi : IntegrableOn (fun _ : ℝ => fee (entropy ν) p x t u) (Icc (1/32:ℝ) (1/16)) :=
    integrable_const _
  refine (hi.add
    ((toll_bound hν hp hx htu).1.const_mul (price p))).mono'
      ((hm.sub_const _).abs.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
  rw [Real.norm_eq_abs,abs_abs]
  exact read_le hν hp hx htu hz

theorem shifted_integrable (hν : IsFreeBoundaryState betaChi ν) (hp : p ∈ Ioc (0:ℝ) (1/384))
    (hx : exp x ≤ 1/16) (htu : t ≤ u) (s : ℝ) :
    IntegrableOn (fun z => |Radial.endpoint (entropy ν) (exp x*z) t u -
      profile (entropy ν) p (s,x)|) (Icc (1/32:ℝ) (1/16)) := by
  have h := (Radial.measurable (Plane.strip hν)).comp
    (show Measurable (fun z : ℝ => ((t,u),exp x*z)) by fun_prop)
  have hm : Measurable (fun z => Radial.endpoint (entropy ν) (exp x*z) t u) := by
    simpa only [Function.comp_def] using h
  refine ((endpoint_integrable hν hp hx htu).add
    (integrable_const |profile (entropy ν) p (t,x) - profile (entropy ν) p (s,x)|)).mono'
      ((hm.sub_const _).abs.aestronglyMeasurable) ?_
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_abs]
  exact abs_sub_le _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Mixed
end
