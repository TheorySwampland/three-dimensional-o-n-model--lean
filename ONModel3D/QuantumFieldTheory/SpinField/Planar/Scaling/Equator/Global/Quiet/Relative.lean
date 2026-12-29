module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Relative.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Relative.Motion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two endpoint caps recover the terminal radial reading on a
quiet sequence. All angles in each band share one remainder, and
the signed gap is tested before taking its absolute value. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Relative

open MeasureTheory Real Set Filter StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.WingMotion (freeSlope)
open Loop Loop.Time Loop.Time.Recovery
open NonGaussian (betaChi)
open Plane (entropy)
open Window (aperture)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ : ProbabilityMeasure ℝ}
    {α p z γ T c : ℝ} {t : ℕ → ℝ} {j : ℕ}

private theorem slope (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p)
    (hx : exp (aperture z j) ≤ 1/16) (s : ℝ)
    (v : ℝ) (hv : v ∈ Ioc 0 (exp (aperture z j))) :
    |freeSlope (entropy ν) v s - gap (entropy ν) j s| ≤
      8*remainder (entropy ν) p z j s*(v/exp (aperture z j))^(-p) := by
  have hu : v/exp (aperture z j) ∈ Ioc (0:ℝ) 1 :=
    ⟨div_pos hv.1 (exp_pos _),(div_le_one (exp_pos _)).mpr hv.2⟩
  have hh := relative_gap_bound hν hp hx hu s
  rw [mul_div_cancel₀ _ (exp_pos _).ne'] at hh
  rw [rpow_neg hu.1.le,mul_comm (8 * _),le_inv_mul_iff₀ (rpow_pos_of_pos hu.1 _)]
  exact hh.trans (by linarith only [(envelope hν hp hx s).1])

theorem terminal (hν : IsFreeBoundaryState betaChi ν)
    (h : Calm (entropy ν) α p z γ t)
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1:ℝ) 2)
    (hT : 0 < T) (n : ℕ) (hc : 0 < c) :
    ∃ C ≥ (0:ℝ), ∀ᶠ j in atTop, ∀ w ∈ Icc (c*exp (aperture z j)) (exp (aperture z j)/32),
      ∀ a ∈ Icc (w/4) (w/2), ∀ᶠ i in atTop,
        |middle (entropy ν) ρ T n t 0 i + Change.caps (entropy ν) ρ T n (t i) w a -
            Change.value (entropy ν) ρ T n (t i) w| ≤ C * exp (-(γ/3)*j) := by
  have ht : 0 ≤ T+3 := by linarith only [hT]
  obtain ⟨B,hB,hb⟩ := h.signed hν (T+3) ht
  have hY := h.positive hν
  obtain ⟨J,hJ,hj⟩ := hY.upper 0 (T+3) ht
  obtain ⟨K,hK,hk⟩ := (motion hν h).upper 0 T hT.le
  have hp := h.power.1
  have hP := price_nonneg (show p ∈ Ioo (0:ℝ) 1 from
    ⟨hp,by linarith only [h.power.2]⟩) hc
  have hv := variation_nonneg hT.le n
  let C := allowance p c T B J n + price p c * ((1/c/p)*K)
  refine ⟨C,by unfold C allowance; positivity,?_⟩
  filter_upwards [hb,hj,hk,hY.regular] with j hb' hj' hk' hi w hw a ha
  have hx := h.aperture_small j
  have hn (s : ℝ) := (envelope hν hp hx s).1
  have hq : exp (-γ*j) ≤ exp (-(γ/3)*j) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [h.gamma])
      (Nat.cast_nonneg _))
  filter_upwards [hb',hj',hk'] with i hb'' hj'' hk''
  have hG (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ T+3) :=
    hb'' u v ((neg_nonpos.mpr ht).trans hu) huv hv
  have hJ' := hj''.trans (mul_le_mul_of_nonneg_left hq hJ)
  have hK' := hk''.trans (mul_le_mul_of_nonneg_left hq hK)
  have hh := averaged hν hρ hT n h.power hx hn hi
    (gap_integrable hν j) (slope hν hp hx) hc hw ha hG hJ'
  refine (hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hK' (by positivity)) hP))).trans_eq ?_
  unfold C allowance
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Relative
