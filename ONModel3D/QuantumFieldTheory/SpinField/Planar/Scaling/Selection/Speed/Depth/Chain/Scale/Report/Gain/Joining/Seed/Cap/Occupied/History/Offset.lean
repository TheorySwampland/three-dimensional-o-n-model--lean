module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History.Shell
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Charge graph offsets to their own sites. Large radii cost a fixed amount per registered site, regardless of how many points use that site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History

open Network Network.Flow Spherical
open Spherical.Atlas (Space area)
open Spherical.Atlas.Gap (cover total mass density)
open Spherical.Mixed (Graph)
open Network.Volume (unitVolume unitVolume_pos)
open MeasureTheory Set Metric
open scoped Classical

variable {s t L D d : ℝ} {z : Space}

namespace Cloud

variable {I : Type} [Fintype I] {p : I → Space} {c u : Cloud}


theorem above (h : ∀ i, c.Contains (p i) s) (hp : ∀ i, ‖p i‖ = 1)
    (hu : ∀ j, ∃ i, dist (u.point j) (p i) ≤ L*s)
    (hL : 0 ≤ L) (hs : 0 < s) (hd : (1+L)*D ≤ 1) :
    (c.add u).high s D ≤ c.high s D + Fintype.card I * shell L := by
  let K := (Fintype.card I:ℝ) * shell L * s
  have hK : 0 ≤ K := mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (shell_nonneg hL)) hs.le
  have hj : IntegrableOn (fun r : ℝ => r^(-2:ℝ)) (Ioi s) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hs
  have hk := hj.mono_set (show Ioc s D ⊆ Ioi s from Ioc_subset_Ioi_self)
  refine (setIntegral_mono_on ((c.add u).integrable hs.le D)
    ((c.integrable hs.le D).add (hk.const_mul K)) measurableSet_Ioc ?_).trans ?_
  · intro t ht
    have ht' := hs.trans ht.1
    have hm := shell_bound h hp hu hL hs ht.1.le
      ((mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ 1+L)).trans hd)
    refine (div_le_div_of_nonneg_right hm (by positivity : 0 ≤ t^4)).trans_eq ?_
    change _ = density c.point c.height t + K * t^(-2:ℝ)
    rw [density,add_div,Real.rpow_neg ht'.le,Real.rpow_two]
    unfold K
    field_simp
  change (∫ t in Ioc s D, density c.point c.height t + K * t^(-2:ℝ)) ≤ _
  rw [integral_add (c.integrable hs.le D) (hk.const_mul _),integral_const_mul]
  refine add_le_add le_rfl ?_
  have he : (∫ t in Ioc s D, t^(-2:ℝ)) ≤ ∫ t in Ioi s, t^(-2:ℝ) :=
    setIntegral_mono_set hj ((ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
      Real.rpow_nonneg (hs.trans ht).le _) (Filter.Eventually.of_forall Ioc_subset_Ioi_self)
  rw [integral_Ioi_rpow_of_lt (by norm_num) hs,show (-2:ℝ)+1 = -1 by norm_num,
    Real.rpow_neg_one,neg_div_neg_eq,div_one] at he
  exact (mul_le_mul_of_nonneg_left he hK).trans_eq (mul_inv_cancel_right₀ hs.ne' _)

theorem offset (h : ∀ i, c.Contains (p i) s) (hp : ∀ i, ‖p i‖ = 1)
    (hu : ∀ j, ∃ i, dist (u.point j) (p i) ≤ L*s)
    (hL : 0 ≤ L) (hs : 0 < s) (hd : (1+L)*D ≤ 1) :
    (c.add u).cost D ≤ c.cost D + u.cost s + Fintype.card I * shell L := by
  rcases le_total D s with hds|hsd
  · exact ((c.subadd u D).trans (add_le_add le_rfl (u.mono hds))).trans
      (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (shell_nonneg hL)))
  rw [(c.add u).split hs.le hsd,c.split hs.le hsd]
  exact (add_le_add (c.subadd u s) (above h hp hu hL hs hd)).trans_eq (by ring)

end Cloud

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History
end
