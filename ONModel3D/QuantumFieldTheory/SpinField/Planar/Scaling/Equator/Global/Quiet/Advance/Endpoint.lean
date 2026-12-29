module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Profile
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Budget.Prefix
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Mixed.Square
import Mathlib.Tactic.Linarith

/-! Recover the mixed-radius aperture from a signed radial primitive,
the two true work integrals, and the rate of the angular average. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Change

open Filter MeasureTheory Set Real StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.WingMotion (freeSlope)
open Potential.Power (probability)
open NonGaussian (betaChi)
open Plane (entropy)
open Loop Loop.Time

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p c x b t u : ℝ}

theorem square (hν : IsFreeBoundaryState betaChi ν) (hb : b ∈ Ioc (0:ℝ) (1/16))
    (htu : t ≤ u) :
    |Radial.mean (entropy ν) b t u - Radial.mean (entropy ν) b t t| ≤
      π/2 * |∫ s in t..u, freeSlope (entropy ν) b s| +
        2*π * (∫ s in t..u, work (entropy ν) b s) := by
  have hl := Fixed.Mixed.edge hν hb htu t
  rw [Variation.symmetric (force_data hν).2.1 hb u t] at hl
  have hu := Fixed.Mixed.edge hν hb htu u
  have hd := plane hν hb t u
  unfold flux at hd
  rw [intervalIntegral.integral_add ((slope_integrable hν b t u).const_mul π)
    ((price_integrable hν hb t u).const_mul (2*π)),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hd
  let I := ∫ s in t..u, freeSlope (entropy ν) b s
  have hlI := mul_le_mul_of_nonneg_left (neg_abs_le I) pi_pos.le
  have huI := mul_le_mul_of_nonneg_left (le_abs_self I) pi_pos.le
  have hw := mul_nonneg pi_pos.le
    (intervalIntegral.integral_nonneg (μ := volume) htu (fun s _ => Fixed.Mixed.work_pos hν hb s))
  exact abs_le.mpr ⟨by linarith only [hl,hlI,hw],by linarith only [hu,hd,huI]⟩

theorem quantile (hν : IsFreeBoundaryState betaChi ν) (hp : p ∈ Ioc (0:ℝ) (1/384))
    (hx : exp x ≤ 1/16) (hc : c ∈ Ioc (0:ℝ) 1)
    (hb : b ∈ Icc (c*exp x) (exp x)) (t : ℝ) :
    |Radial.mean (entropy ν) b t t - profile (entropy ν) p (t,x)| ≤
      (1/c/p)*angleRate (entropy ν) p (t,x) := by
  let _ := probability hp.1
  let M (z : ℝ) := Radial.mean (entropy ν) z t t
  let P := profile (entropy ν) p (t,x)
  let Δ := M (exp x) - P
  let f (z : ℝ) := M (exp x) - M (exp x*z)
  obtain ⟨C,_,hC⟩ := linear hν
  have hi := mix_integrable hp.1 (mean_slice (Plane.strip hν) t)
    (fun u hu => (le_add_of_nonneg_right (abs_nonneg _)).trans (hC t u hu)) hx
  have hs := Radial.sector (Plane.strip hν) (force_data hν).2.1
  have hm : AntitoneOn f (Ioc 0 1) := fun _ hz _ hy h => sub_le_sub_left
    (hs.order t t (time_aperture hx hz) (time_aperture hx hy)
      (mul_le_mul_of_nonneg_left h (exp_pos x).le)) _
  have hn (z : ℝ) (hz : z ∈ Ioc (0:ℝ) 1) : 0 ≤ f z := sub_nonneg.mpr
    (hs.order t t (time_aperture hx hz) ⟨exp_pos _,hx⟩
      (mul_le_of_le_one_right (exp_pos _).le hz.2))
  have hpow : c ≤ c^p := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge hc.1 hc.2
      (show p ≤ 1 by linarith only [hp.2])
  have hk := (mul_le_mul_of_nonneg_right hpow (hn c hc)).trans
    (Fixed.prefix (f := f) hp.1 hc ((integrable_const _).sub hi) hn hm)
  change c*(M (exp x) - M (exp x*c)) ≤ ∫ z, M (exp x) - M (exp x*z) ∂Potential.Power.law p at hk
  rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul] at hk
  have hΔ : 0 ≤ Δ := (mul_nonneg hc.1.le (hn c hc)).trans hk
  have hl : M (exp x) - M (c*exp x) ≤ Δ/c := (le_div_iff₀ hc.1).mpr (by
    rw [mul_comm, mul_comm c (exp x)]
    exact hk)
  have hu : Δ ≤ Δ/c := (le_div_iff₀ hc.1).mpr (mul_le_of_le_one_right hΔ hc.2)
  have hbc : b ∈ Ioc (0:ℝ) (1/16) :=
    ⟨(mul_pos hc.1 (exp_pos _)).trans_le hb.1,hb.2.trans hx⟩
  have hmc : M (c*exp x) ≤ M b :=
    hs.order t t ⟨mul_pos hc.1 (exp_pos _),hb.1.trans hbc.2⟩ hbc hb.1
  have hmb : M b ≤ M (exp x) := hs.order t t hbc ⟨exp_pos _,hx⟩ hb.2
  have hcoef : (1/c/p)*angleRate (entropy ν) p (t,x) = Δ/c := by
    change (1/c/p)*(p*Δ) = Δ/c
    rw [← mul_assoc,div_mul_cancel₀ _ hp.1.ne',one_div,inv_mul_eq_div]
  rw [hcoef]
  change |M b-P| ≤ Δ/c
  exact abs_le.mpr ⟨by linarith only [hmc,hl,hΔ],by linarith only [hmb,hu]⟩

/-- The two primitive errors before the radial label and time averages. -/
def endpointError (S : Finset Sweep.Site → ℝ) (p c x b t u : ℝ) :=
  (1/c/p)*angleRate S p (t,x) +
    π/2 * |∫ s in t..u, freeSlope S b s| + 2*π * (∫ s in t..u, work S b s)

private theorem mean_error (hν : IsFreeBoundaryState betaChi ν) (hp : p ∈ Ioc (0:ℝ) (1/384))
    (hx : exp x ≤ 1/16) (hc : c ∈ Ioc (0:ℝ) 1)
    (hb : b ∈ Icc (c*exp x) (exp x)) (htu : t ≤ u) :
    |Radial.mean (entropy ν) b t u - profile (entropy ν) p (t,x)| ≤
      endpointError (entropy ν) p c x b t u := by
  have hbc : b ∈ Ioc (0:ℝ) (1/16) :=
    ⟨(mul_pos hc.1 (exp_pos _)).trans_le hb.1,hb.2.trans hx⟩
  refine (abs_sub_le _ (Radial.mean (entropy ν) b t t) _).trans ?_
  unfold endpointError
  linarith only [square hν hbc htu,quantile hν hp hx hc hb t]

theorem endpoint (hν : IsFreeBoundaryState betaChi ν) (hp : p ∈ Ioc (0:ℝ) (1/384))
    (hx : exp x ≤ 1/16) (hc : c ∈ Ioc (0:ℝ) 1)
    (hb : b ∈ Icc (c*exp x) (exp x/2)) (htu : t ≤ u) :
    |Radial.endpoint (entropy ν) b t u - profile (entropy ν) p (t,x)| ≤
      2*endpointError (entropy ν) p c x (2*b) t u + endpointError (entropy ν) p c x b t u := by
  have hpos : 0 < b := (mul_pos hc.1 (exp_pos _)).trans_le hb.1
  have hb₁ : b ∈ Icc (c*exp x) (exp x) :=
    ⟨hb.1,hb.2.trans (half_le_self (exp_pos x).le)⟩
  have hb₂ : 2*b ∈ Icc (c*exp x) (exp x) :=
    ⟨by linarith only [hpos,hb.1],by linarith only [hb.2]⟩
  have hs := Radial.sector (Plane.strip hν) (force_data hν).2.1
  have hl := hs.lower ⟨hpos,hb₁.2.trans hx⟩ t u
  have hu := hs.upper hpos (hb₂.2.trans hx) t u
  have h₁ := abs_le.mp (mean_error hν hp hx hc hb₁ htu)
  have hm := mean_error hν hp hx hc hb₂ htu
  have h₂ := abs_le.mp hm
  have hn := (abs_nonneg _).trans hm
  exact abs_le.mpr ⟨by linarith only [hl,h₁.1,hn],by linarith only [hu,h₁.1,h₂.2]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Change
end
