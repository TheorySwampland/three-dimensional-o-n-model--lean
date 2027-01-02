module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Physical
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Increasing the cutoff from the local scale of a middle graph costs at most the volume of the whole sphere in those units. This estimate is independent of its number of letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Belt

open Spherical
open Spherical.Mixed (Graph)
open Spherical.Atlas (area)
open Spherical.Atlas.Gap
open MeasureTheory Set

variable {s R : ℝ}

theorem integral_bound (hs : 0 < s) (h : s ≤ R) :
    (∫ t in Ioc s R, (t^4)⁻¹ ∂volume) ≤ (s^3)⁻¹ := by
  have he : (0:ℝ) ∉ Set.uIcc s R := by
    rw [Set.uIcc_of_le h]
    exact fun ht => hs.not_ge ht.1
  rw [← intervalIntegral.integral_of_le h]
  have ht (t : ℝ) : (t^4)⁻¹ = t^(-4:ℤ) := by norm_num
  simp_rw [ht]
  rw [integral_zpow (Or.inr ⟨by norm_num,he⟩)]
  norm_num
  have hR := hs.trans_le h
  linarith only [show 0 ≤ (R^3)⁻¹ by positivity,show 0 ≤ (s^3)⁻¹ by positivity]

theorem increase (g : Graph) (hs : 0 < s) (h : s ≤ R) :
    g.gap R ≤ g.gap s + area.real univ * (s^3)⁻¹ := by
  have hi := integrable g.initial_pos g.point R
  have hv : IntegrableOn (fun t : ℝ => (t^4)⁻¹) (Ioc s R) :=
    (((continuousOn_id.pow 4).inv₀ fun t (ht : t ∈ Icc s R) =>
      (pow_pos (hs.trans_le ht.1) 4).ne').integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
  unfold Mixed.Graph.gap total
  rw [← Ioc_union_Ioc_eq_Ioc hs.le h,setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
    measurableSet_Ioc (hi.mono_set (Ioc_subset_Ioc_right h))
    (hi.mono_set (Ioc_subset_Ioc_left hs.le))]
  refine add_le_add le_rfl (le_trans ?_
    (mul_le_mul_of_nonneg_left (integral_bound hs h) measureReal_nonneg))
  rw [← integral_const_mul]
  refine setIntegral_mono_on (hi.mono_set (Ioc_subset_Ioc_left hs.le)) (hv.const_mul _)
    measurableSet_Ioc ?_
  intro t ht
  rw [density,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (measureReal_mono (subset_univ _)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Belt
end
