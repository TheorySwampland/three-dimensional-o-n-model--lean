module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Surface.Mass
import Mathlib.Tactic.FieldSimp

/-! At each ancestor the cubic area bound and length of the scale interval cancel the inverse fourth power of its lower radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch

open Filter MeasureTheory Set Metric
open scoped Classical
variable {ι σ : Type} [Fintype ι] [Fintype σ]
    {p : ι → Space} {a : ι → ℝ} {q : σ → Space} {s : σ → ℝ}
    {c C R D r : ℝ} {z : Space}
set_option maxHeartbeats 900000

def fee (c C : ℝ) := C * (outerCost * (2*C)^3 / c^4)

theorem integrable_weight (c C R : ℝ) : Integrable (weight c C R) := by
  unfold weight
  exact (integrable_indicator_iff measurableSet_Ioc).mpr
    (integrableOn_const (measure_Ioc_lt_top.ne))

theorem integrated (hR : 0 < R) (hC : 0 < C) (hc : 0 < c) :
    (∫ r, weight c C R r) = fee c C := by
  unfold weight fee
  rw [integral_indicator measurableSet_Ioc,setIntegral_const,
    Real.volume_real_Ioc_of_le (mul_pos hC hR).le,sub_zero,smul_eq_mul]
  field_simp

theorem Covers.bound (h : Covers p a q s c C D) (hc : 0 < c) (hC : 0 < C)
    (hq : ∀ j, ‖q j‖ = 1) (hs : ∀ j, 0 < s j) (ha : ∀ i, 0 < a i) :
    total p a D ≤ Fintype.card σ * fee c C := by
  rw [total,← integral_indicator measurableSet_Ioc]
  have ht : Integrable ((Ioc 0 D).indicator (density p a)) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrable ha p D)
  have hi : Integrable (fun r => ∑ j, weight c C (s j) r) :=
    integrable_finsetSum _ (fun j _ => integrable_weight ..)
  refine (integral_mono ht hi ?_).trans_eq ?_
  · intro r
    by_cases hr : r ∈ Ioc 0 D
    · rw [indicator_of_mem hr]
      exact h.density_le hc hC hq hs hr
    rw [indicator_of_notMem hr]
    exact Finset.sum_nonneg fun j _ => weight_nonneg hC (hs j) c r
  rw [integral_finsetSum _ (fun _ _ => integrable_weight ..)]
  have he (j) := integrated (hs j) hC hc
  simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch
end
