module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Source.Hemisphere
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Patch
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! The rescaled hemisphere source at a cap gives precisely one power
of the sine. The same error bound works at all three radii on the patch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Source

open Filter Real Set
open scoped Topology

/-- Source after taking a spherical cap of radius `r` to a hemisphere. -/
def strength (ν T r : ℝ) := T * sin r ^ ν⁻¹

variable {ν T r b f C : ℝ} {F ε : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    {η : ℝ × ℝ → ℝ}

theorem sin_pos (hr : r ∈ Icc (2/5 : ℝ) (11/5)) : 0 < sin r :=
  sin_pos_of_pos_of_lt_pi (by linarith only [hr.1]) (by linarith only [hr.2, pi_gt_three])

theorem power (hν : 0 < ν) (ht : 0 < T) (hr : 0 < sin r) :
    strength ν T r ^ ν = T ^ ν * sin r := by
  rw [strength, mul_rpow ht.le (rpow_pos_of_pos hr _).le, ← rpow_mul hr.le,
    inv_mul_cancel₀ hν.ne', rpow_one]

theorem uniform_strength (hν : 0 < ν) :
    ∃ c : ℝ, 0 < c ∧ ∀ T > 0, ∀ r ∈ Icc (2/5 : ℝ) (11/5), c * T ≤ strength ν T r := by

  obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (show (2/5:ℝ) ≤ 11/5 by norm_num)) continuous_sin.continuousOn
  refine ⟨sin x ^ ν⁻¹, rpow_pos_of_pos (sin_pos hx) _, fun T hT r hr => ?_⟩
  rw [strength, mul_comm T]
  exact mul_le_mul_of_nonneg_right
    (rpow_le_rpow (sin_pos hx).le (hm hr) (inv_nonneg.mpr hν.le)) hT.le

theorem cap (hν : 0 < ν) (hC : 0 ≤ C)
    (hf : ∀ᶠ t in atTop, |hemisphere ν F t - (f + b * t ^ ν)| ≤ C * t ^ (-ν))
    (he : Tendsto ε atTop (𝓝 0))
    (hu : ∀ᶠ T in atTop, ContinuousOn (U T) (Icc (2/5) (11/5)) ∧
      ∀ r ∈ Icc (2/5 : ℝ) (11/5), |U T r - hemisphere ν F (strength ν T r)| ≤ ε T)
    (hw : Weight η) (hp : tsupport η ⊆ patch) : Expansion η U f := by
  obtain ⟨c,hc,hc'⟩ := uniform_strength hν
  have ht : Tendsto (fun t => c * t) atTop atTop := tendsto_id.const_mul_atTop hc
  have hv := he.add (((tendsto_rpow_neg_atTop hν).comp ht).const_mul C)
  rw [mul_zero, add_zero] at hv
  refine hw.expansion hp (c := fun T => b * T ^ ν) hv ?_
  obtain ⟨t₀,hd⟩ := eventually_atTop.mp hf
  filter_upwards [eventually_gt_atTop (0:ℝ), ht.eventually (eventually_ge_atTop t₀), hu]
    with T hT hT' h
  refine ⟨h.1, fun r hr => ?_⟩
  have hs := hc' T hT r hr
  have ha := hd _ (le_trans hT' hs)
  rw [power hν hT (sin_pos hr), ← mul_assoc] at ha
  refine (abs_sub_le _ (hemisphere ν F (strength ν T r)) _).trans
    (add_le_add (h.2 r hr) (ha.trans ?_))
  exact mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_nonpos (mul_pos hc hT) hs (neg_nonpos.mpr hν.le)) hC

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Source
end
