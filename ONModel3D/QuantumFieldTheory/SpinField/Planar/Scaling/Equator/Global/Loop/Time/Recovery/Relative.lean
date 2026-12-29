module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Recovery.Variation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The same discrepancy controls every inner label, including
families of labels approaching zero. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Recovery

open Filter MeasureTheory Set Real StatisticalMechanics
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.Loop
open NonGaussian (betaChi)
open Plane (entropy)
open Window (aperture lossRate table)

variable {S : Finset Sweep.Site → ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {α p z C D γ q : ℝ} {T t : ℕ → ℝ} {k : ℕ → ℕ}

variable {x a b u H K : ℝ} {j : ℕ}

open Solo (signal cap)


open Probe.Straight
open UniqueCFT.Selection.WingMotion (freeSlope)

theorem relative_gap_bound (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p)
    (hx : exp (aperture z j) ≤ 1/16) (hu : u ∈ Ioc (0:ℝ) 1) (s : ℝ) :
    u^p * |freeSlope (entropy ν) (exp (aperture z j) * u) s - gap (entropy ν) j s| ≤
      2*remainder (entropy ν) p z j s := by
  have hm := abs_sub_le (freeSlope (entropy ν) (exp (aperture z j)*u) s)
    (freeSlope (entropy ν) (exp (aperture z j)) s) (gap (entropy ν) j s)
  refine (mul_le_mul_of_nonneg_left hm (rpow_nonneg hu.1.le p)).trans ?_
  rw [mul_add,two_mul]
  exact add_le_add (relative_le hν hp hx hu s)
    ((mul_le_of_le_one_left (abs_nonneg _) (rpow_le_one hu.1.le hu.2 hp.le)).trans
      (envelope hν hp hx s).2.2.1)

theorem gap_integrable (hν : IsFreeBoundaryState betaChi ν) (j : ℕ) (a b : ℝ) :
    IntervalIntegrable (gap (entropy ν) j) volume a b :=
  integral_of_weighted zero_lt_one (gap_weighted hν zero_lt_one j 0) a b

theorem Calm.relative_gap (h : Calm (entropy ν) α p z γ t)
    (hν : IsFreeBoundaryState betaChi ν) (a b : ℝ) (hab : a ≤ b) :
    ∃ C ≥ (0:ℝ), ∀ᶠ j in atTop, ∀ᶠ i in atTop, ∀ u ∈ Ioc (0:ℝ) 1,
      (∫ s in a..b, |freeSlope (entropy ν) (exp (aperture z j)*u) (t i+s) -
        gap (entropy ν) j (t i+s)|) ≤ C*u^(-p)*exp (-γ*j) := by
  have hG := (h.positive hν).scale zero_le_two
  obtain ⟨C,hC,hc⟩ := hG.upper a b hab
  refine ⟨C,hC,?_⟩
  filter_upwards [hG.shifted,hc] with j hj hh
  filter_upwards [hh] with i hi u hu
  rw [rpow_neg hu.1.le,mul_comm C, mul_assoc,le_inv_mul_iff₀ (rpow_pos_of_pos hu.1 p),
    ← intervalIntegral.integral_const_mul]
  refine le_trans (intervalIntegral.integral_mono_on hab ?_ (hj (t i) a b)
    (fun s _ => relative_gap_bound hν h.power.1 (h.aperture_small j) hu _)) hi
  have hm := (slope_integrable hν (exp (aperture z j)*u) (t i+a) (t i+b)).sub
    (gap_integrable hν j (t i+a) (t i+b))
  simpa only [add_sub_cancel_left,Real.norm_eq_abs] using
    ((hm.comp_add_left (t i)).norm.const_mul (u^p))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Recovery
