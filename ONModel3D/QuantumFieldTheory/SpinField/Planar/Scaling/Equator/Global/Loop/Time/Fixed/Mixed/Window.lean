module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Budget.Integral
import Mathlib.Tactic.Linarith

/-! The same enlarged symmetric time interval pays for a translated
budget segment and for the change of the unsmoothed signed profile. -/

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

variable {R s a c : ℝ}

def window (S : Finset Sweep.Site → ℝ) (p x R s : ℝ) :=
  ∫ z in -R..R, budget S p x (s+z)

theorem window_nonneg (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (hR : 0 ≤ R) (s : ℝ) :
    0 ≤ window (entropy ν) p x R s :=
  intervalIntegral.integral_nonneg (neg_le_self hR) fun z _ =>
    zero_le_one.trans (budget_one hν hp hx (s+z))

theorem segment (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (hl : s-R ≤ t) (htu : t ≤ u) (hr : u ≤ s+R) :
    (∫ v in t..u, budget (entropy ν) p x v) ≤ window (entropy ν) p x R s := by
  rw [window,intervalIntegral.integral_comp_add_left,← sub_eq_add_neg]
  exact intervalIntegral.integral_mono_interval hl htu hr
    (.of_forall fun z => zero_le_one.trans (budget_one hν hp hx z))
    (budget_integrable hν hp hx _ _)

private theorem forward (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (hl : s-R ≤ t) (htu : t ≤ u) (hr : u ≤ s+R) :
    |profile (entropy ν) p (u,x) - profile (entropy ν) p (t,x)| ≤
      window (entropy ν) p x R s := by
  have hd := local_integral (driver_weighted hν zero_lt_one hp hx) t u
  have hi : IntervalIntegrable (fun z => |driver (entropy ν) p x z|) volume t u := by
    simpa only [Real.norm_eq_abs] using hd.norm
  rw [driver_increment hν hp hx t u]
  exact (intervalIntegral.abs_integral_le_integral_abs htu).trans
    ((intervalIntegral.integral_mono_on htu hi (budget_integrable hν hp hx t u)
      (fun z _ => driver_le hν hp hx z)).trans (segment hν hp hx hl htu hr))

theorem shift (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (ht : |t-s| ≤ R) :
    |profile (entropy ν) p (t,x) - profile (entropy ν) p (s,x)| ≤
      window (entropy ν) p x R s := by
  have h := abs_le.mp ht
  rcases le_total s t with h₁|h₁
  · exact forward hν hp hx (by linarith only [abs_nonneg (t-s),ht]) h₁
      (by linarith only [h.2])
  rw [abs_sub_comm]
  exact forward hν hp hx (by linarith only [h.1]) h₁ (by linarith only [abs_nonneg (t-s),ht])

theorem shifted (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (ha : |a| ≤ R) (hc : |c| ≤ R) (hac : a ≤ c) (s : ℝ) :
    |profile (entropy ν) p (s+a,x) - profile (entropy ν) p (s,x)| +
      (∫ v in (s+a)..(s+c), budget (entropy ν) p x v) ≤ 2 * window (entropy ν) p x R s := by
  rw [two_mul]
  refine add_le_add (shift hν hp hx (by rwa [add_sub_cancel_left])) ?_
  exact segment hν hp hx (by linarith only [(abs_le.mp ha).1]) (add_le_add_right hac _)
    (add_le_add_right (abs_le.mp hc).2 _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Mixed
end
