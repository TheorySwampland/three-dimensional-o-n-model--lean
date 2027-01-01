module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Density
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Integrate the shell estimate to enlarge the spherical gap cutoff.
The root contributes a logarithm of the scale ratio, while the
remaining cost is linear in the number of occupied cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Reference
open Atlas
open Network.Volume (unitVolume unitVolume_pos)
open MeasureTheory Set Metric

namespace Registration

variable {I : Type*} {G : Gas I} {S T : Finset I} {p : I → Space}
    {h r s H L D : ℝ}


variable {J : Type*} [Fintype J] {q : J → Space} {a : J → ℝ}


theorem enlarge (hc : G.Connected S) (hp : ∀ i, ‖p i‖ = 1)
    (hz : ∀ i j, G.clash i j → dist (p i) (p j) ≤ H*s)
    (hx : ∀ j, ∃ i ∈ S, dist (q j) (p i) ≤ L*s) (ha : ∀ j, 0 < a j)
    (hl : 0 ≤ L) (hh : 0 ≤ H) (hs : 0 < s) (hd : s ≤ D) :
    Gap.total q a D ≤ Gap.total q a s +
      (rootCost L*Real.log (D/s) + S.card*edgeCost L H) := by
  have ht := hs.trans_le hd
  have hi : IntegrableOn (fun r : ℝ => r⁻¹) (Ioc s D) :=
    ((continuousOn_id.inv₀ fun r (hr : r ∈ Icc s D) =>
      (hs.trans_le hr.1).ne').integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
  have hj : IntegrableOn (fun r : ℝ => r^(-2:ℝ)) (Ioi s) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hs
  have hk := hj.mono_set (show Ioc s D ⊆ Ioi s from Ioc_subset_Ioi_self)
  let C := S.card*edgeCost L H*s
  have hf := Gap.integrable ha q D
  unfold Gap.total
  rw [← Ioc_union_Ioc_eq_Ioc hs.le hd,setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
    measurableSet_Ioc (hf.mono_set (Ioc_subset_Ioc_right hd))
    (hf.mono_set (Ioc_subset_Ioc_left hs.le))]
  refine add_le_add le_rfl ((setIntegral_mono_on (hf.mono_set (Ioc_subset_Ioc_left hs.le))
    ((hi.const_mul (rootCost L)).add (hk.const_mul C)) measurableSet_Ioc
    (fun _ hr => density hc hp hz hx hl hh hs hr.1.le)).trans ?_)
  change (∫ r in Ioc s D, rootCost L*r⁻¹ + C*r^(-2:ℝ)) ≤ _
  rw [integral_add (hi.const_mul _) (hk.const_mul _),integral_const_mul,integral_const_mul,
    ← integral_inv_of_pos hs ht,intervalIntegral.integral_of_le hd]
  refine add_le_add le_rfl ?_
  have hm : (∫ r in Ioc s D, r^(-2:ℝ)) ≤ ∫ r in Ioi s, r^(-2:ℝ) :=
    setIntegral_mono_set hj ((ae_restrict_mem measurableSet_Ioi).mono fun r hr =>
      Real.rpow_nonneg (hs.trans hr).le _) (Filter.Eventually.of_forall Ioc_subset_Ioi_self)
  rw [integral_Ioi_rpow_of_lt (by norm_num) hs,show (-2:ℝ)+1 = -1 by norm_num,
    Real.rpow_neg_one,neg_div_neg_eq,div_one] at hm
  have hv := unitVolume_pos
  refine (mul_le_mul_of_nonneg_left hm (by unfold C edgeCost; positivity : 0 ≤ C)).trans_eq ?_
  unfold C
  field_simp

end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
