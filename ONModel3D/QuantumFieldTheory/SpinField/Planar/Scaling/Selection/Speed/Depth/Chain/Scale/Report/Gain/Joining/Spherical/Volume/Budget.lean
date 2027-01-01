module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Large
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Lower

/-! The global chart penalty is paid by a fixed multiple of the inverse cube of the upper scale, plus the gap integral of the original diagram. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

variable {z w : Space} {r s d : ℝ}

namespace Gap

variable {ι ι' : Type*} [Fintype ι] [Fintype ι'] {p : ι → Space} {a : ι → ℝ}
  {q : ι' → Space} {c : ι' → ℝ} {D : ℝ}


open Network.Volume (center dist_center balls unitVolume unitVolume_pos)
variable {x : ι → Point 2} {t : ι → ℝ} {y : Point 2} {R : ℝ}

def allowance : ℝ := 8^3 * area.real univ + 4^3*(3*17+1)*unitVolume

theorem allowance_pos : 0 < allowance :=
  add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) measureReal_nonneg)
    (mul_pos (by norm_num) unitVolume_pos)

theorem cost_bound (hR : 0 < R) (hR' : R ≤ 1) :
    cost (8/R) R ≤ allowance * (R^3)⁻¹ := by
  have hp : 0 < R⁻¹ := by positivity
  have hu := (one_le_inv₀ hR).mpr hR'
  have hs : R⁻¹ ≤ (R^3)⁻¹ := by
    rw [← inv_pow]
    exact le_self_pow₀ hu (by decide)
  have h₁ : 1 ≤ (R^3)⁻¹ := hu.trans hs
  have hl := Real.log_le_sub_one_of_pos
    (by positivity : 0 < (4*(8/R)+2)/2)
  have he : Real.log ((4*(8/R)+2)/2) ≤ 17 * (R^3)⁻¹ := by
    refine hl.trans ?_
    rw [div_eq_mul_inv (8:ℝ)]
    linarith only [hp,hs]
  unfold cost allowance
  linarith only [mul_le_mul_of_nonneg_left he unitVolume_pos.le,
    mul_le_mul_of_nonneg_left h₁ unitVolume_pos.le]

theorem compare_cost (hD : 0 ≤ D) (hs : 0 < s) (hd : D ≤ 8/s)
    (hR : 0 < R) (hR' : R ≤ 1)
    (hp : unitVolume * Real.log (R/s) ≤ 8*r) (hr : 0 ≤ r) :
    cost D R ≤ allowance * (R^3)⁻¹ + 1536*r := by
  have he := cost_bound hR hR'
  have hw : unitVolume * Real.log ((4*D+2)/2) ≤
      unitVolume * Real.log ((4*(8/R)+2)/2) + 8*r := by
    rcases le_total s R with h|h
    · have ht : (4*D+2)/2 ≤ ((4*(8/R)+2)/2)*(R/s) := by
        have hf := (le_div_iff₀ hs).mp hd
        field_simp
        linarith only [hf,h]
      have hm := Real.log_le_log (by positivity) ht
      rw [Real.log_mul (by positivity) (by positivity)] at hm
      linarith only [hp,mul_le_mul_of_nonneg_left hm unitVolume_pos.le]
    have ht := hd.trans (div_le_div_of_nonneg_left (by norm_num) hR h)
    exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
        (by linarith only [ht])) unitVolume_pos.le) (by positivity)
  unfold cost at he ⊢
  linarith only [he,hw]

end Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
