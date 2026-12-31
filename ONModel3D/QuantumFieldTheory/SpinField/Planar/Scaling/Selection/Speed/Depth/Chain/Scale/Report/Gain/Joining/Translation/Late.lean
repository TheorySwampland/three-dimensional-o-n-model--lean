module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Paid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Tube
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An exponential charge on late attachments survives the cost of sparse readings and Cauchy extraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation

open MeasureTheory Filter Reference Reflect.Readout
open scoped Classical Topology

open Metric
open Real (exp)

/-- x is the full reading and z is the sum retained through the common cutoff.
The logarithmic diameter enters only in the available total charge. -/
structure Cut (s B c : ℝ) (m a : ℕ) (x z : ℂ → ℂ) : Prop where
  regular : DifferentiableOn ℂ z (ball 0 s)
  paid : ∀ t ∈ ball (0:ℂ) s, ∃ (n : ℕ) (r : ℝ),
    r*n ≤ B * ‖t‖ * (a+1:ℝ) ∧ Paid B (exp (c*m)) n r (x t) (z t)

variable {s B c R : ℝ} {m a k : ℕ} {x z : ℂ → ℂ}

theorem Cut.bound (h : Cut s B c m a x z) (hB : 1 ≤ B) (hc : 0 < c)
    {t : ℂ} (ht : t ∈ ball (0:ℂ) s) :
    ‖x t‖ ≤ B * exp (B * ‖t‖ * (a+1:ℝ)) ∧
      ‖x t-z t‖ ≤ B * exp (B * ‖t‖ * (a+1:ℝ) - c*m) := by
  obtain ⟨n,r,hr,he⟩ := h.paid t ht
  have hb := zero_le_one.trans hB
  have hh := he.bound (Real.one_le_exp_iff.mpr (by positivity)) hb
  have hl := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hr) hb
  refine ⟨hh.1.trans hl,?_⟩
  rw [Real.exp_sub,← mul_div_assoc,le_div_iff₀' (Real.exp_pos _)]
  exact hh.2.trans hl

theorem Cut.jet (h : Cut s B c m a x z) (hB : 1 ≤ B) (hc : 0 < c)
    (hx : DifferentiableOn ℂ x (ball 0 s)) (ha : a+1 ≤ m)
    (hr : 0 < R) (hs : R < s) (h₁ : R ≤ 1) (h₂ : B*R ≤ c/2)
    {j : ℕ} (hj : j ≤ k) :
    |Translation.jet x j - Translation.jet z j| ≤ (B/R^k) * exp (-(c/2)*m) := by
  have hb := zero_le_one.trans hB
  have he (t : ℂ) (ht : t ∈ sphere (0:ℂ) R) :
      ‖x t-z t‖ ≤ B * exp (-(c/2)*m) := by
    refine (h.bound hB hc (sphere_subset_ball hs ht)).2.trans ?_
    apply mul_le_mul_of_nonneg_left _ hb
    rw [Real.exp_le_exp,show ‖t‖ = R by simpa [Metric.mem_sphere] using ht]
    have hn : (a+1:ℝ) ≤ m := by exact_mod_cast ha
    linarith only [mul_le_mul h₂ hn (by positivity) (half_pos hc).le]
  refine (jet_distance hx h.regular hr hs he j).trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_of_le_one hr.le h₁ hj)

theorem cut_radius (hs : 0 < s) (hB : 1 ≤ B) (hc : 0 < c) :
    ∃ R : ℝ, 0 < R ∧ R < s ∧ R ≤ 1 ∧ B*R ≤ c/2 := by
  have hb := zero_lt_one.trans_le hB
  refine ⟨min (min 1 (s/2)) (c/2/B),by positivity,
    ((min_le_left ..).trans (min_le_right ..)).trans_lt (half_lt_self hs),
    (min_le_left ..).trans (min_le_left ..),?_⟩
  exact (le_div_iff₀' hb).mp (min_le_right ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation
end
