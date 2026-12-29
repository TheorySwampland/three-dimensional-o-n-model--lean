module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Change.Raw
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Drift.Budget
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A mean-value point in the preceding aperture band controls
the angle derivative at its smaller end. The radial mean in that
derivative is monotone, so no second derivative is required. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Change

open Filter Set Real MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Plane (entropy)
open Loop Loop.Time Loop.Time.Recovery
open Window (aperture table ReadingLimit)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {α p z γ x q : ℝ} {t : ℕ → ℝ}

theorem angle_step (hν : IsFreeBoundaryState betaChi ν)
    (hp : 0 < p) (hx : exp x < 1/16) (s : ℝ) :
    angleRate (entropy ν) p (s,x-16) ≤ (p+1/16) *
      (profile (entropy ν) p (s,x) - profile (entropy ν) p (s,x-16)) := by
  let f (y : ℝ) := profile (entropy ν) p (s,y)
  let g (y : ℝ) := angleRate (entropy ν) p (s,y)
  have h : x-16 < x := by linarith
  have hd (y : ℝ) (hy : y ≤ x) : HasDerivAt f (g y) y :=
    profile_derivative hν hp ((exp_le_exp.mpr hy).trans_lt hx) s
  have hf : ContinuousOn f (Icc (x-16) x) :=
    fun y hy => (hd y hy.2).continuousAt.continuousWithinAt
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope f g h hf (fun y hy => hd y hy.2.le)
  rw [show x-(x-16) = 16 by ring] at he
  have hu' : MonotoneOn f (Icc (x-16) x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hf
      (fun y hy => (hd y (interior_subset hy).2).differentiableAt.differentiableWithinAt)
    intro y hy
    have h₀ := (interior_subset hy).2
    rw [(hd y h₀).deriv]
    exact profile_order hν hp ((exp_le_exp.mpr h₀).trans hx.le) s
  have hfu := mul_le_mul_of_nonneg_left
    (hu' (Ioo_subset_Icc_self hu) (right_mem_Icc.mpr h.le) hu.2.le) hp.le
  have hμ := (Radial.sector (Plane.strip hν) (force_data hν).2.1).order s s
    (show exp (x-16) ∈ Ioc (0:ℝ) (1/16) from
      ⟨exp_pos _,(exp_le_exp.mpr h.le).trans hx.le⟩)
    (show exp u ∈ Ioc (0:ℝ) (1/16) from ⟨exp_pos u,(exp_le_exp.mpr hu.2.le).trans hx.le⟩)
    (exp_le_exp.mpr hu.1.le)
  change p * (Radial.mean (entropy ν) (exp (x-16)) s s - f (x-16)) ≤
    (p+1/16) * (f x - f (x-16))
  change p * (Radial.mean (entropy ν) (exp u) s s - f u) = _ at he
  linarith only [he,hfu,mul_le_mul_of_nonneg_left hμ hp.le]

theorem angle_profile (hν : IsFreeBoundaryState betaChi ν)
    (h : Calm (entropy ν) α p z γ t)
    (hq : ReadingLimit (table (potential (entropy ν) α p) z) t 0 q) (A : ℝ) :
    ∃ K ≥ (0:ℝ), ∀ᶠ j in atTop, ∀ᶠ i in atTop, ∀ u : ℝ, |u| ≤ A →
      angleRate (entropy ν) p (t i+u,aperture z j) ≤ K * exp (-(γ/3)*j) := by
  obtain ⟨L,hL,hl⟩ := raw_profile hν h hq A
  obtain ⟨N,hN⟩ := eventually_atTop.mp hl
  have hp := h.power.1
  refine ⟨(p+1/16) * (L*exp (γ/3)+L),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (N+1)] with j hj
  filter_upwards [hN (j-1) (by omega),hN j (by omega)] with i hi hi' u hu
  have ha : aperture z (j-1) - 16 = aperture z j := by
    rw [← Window.aperture_succ,Nat.sub_add_cancel (show 1 ≤ j by omega)]
  have he : exp (-(γ/3)*((j-1:ℕ):ℝ)) = exp (γ/3)*exp (-(γ/3)*j) := by
    rw [← exp_add,Nat.cast_sub (by omega : 1 ≤ j),Nat.cast_one]
    congr 1
    ring
  have hx : exp (aperture z (j-1)) < 1/16 :=
    Drift.late_aperture h.size le_rfl
  have h₁ := (abs_le.mp (hi u hu)).2
  rw [he] at h₁
  have h₂ := (abs_le.mp (hi' u hu)).1
  have hm := angle_step hν hp hx (t i+u)
  rw [ha] at hm
  rw [mul_assoc (p+1/16)]
  exact hm.trans (mul_le_mul_of_nonneg_left (by linarith only [h₁,h₂]) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Change
