module

public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Taper
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The change in the full field reading is bounded by twice the local
drive. In particular the multiplier may vanish. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average

open LeeYang
open LayerBridge.Capacity (covariance_add covariance_scale mean_const_mul)
open ExternalField.Mixed (covariance_sum_right)

namespace Rotor

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (R : Rotor V E)

/-- The field and ordinary-edge terms in disorder/average.md (4). -/
def drive (x : V) : ℝ :=
  R.f x * R.moment x 1 + ∑ e, R.near x e * R.mixed (R.u e) (R.v e)

theorem drive_nonneg (x : V) : 0 ≤ R.drive x :=
  add_nonneg (mul_nonneg (R.field _) (R.read_nonneg _))
    (Finset.sum_nonneg fun e _ => mul_nonneg (R.near_nonneg x e) (R.read_nonneg _))

theorem slope_cov (x : V) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    mean (R.taper x t ht).spin (R.mark x) +
      covariance (R.taper x t ht).spin (R.taper x t ht).probe (R.slope x) ≤
        2 * R.drive x := by
  let W := R.taper x t ht
  have h1 : W.moment x 1 ≤ R.moment x 1 := R.taper_read x ht ht' _
  have h2 (e : E) : W.mixed (R.u e) (R.v e) ≤ R.mixed (R.u e) (R.v e) :=
    R.taper_read x ht ht' _
  have h3 : mean W.spin (R.mark x) ≤ R.f x * R.moment x 1 := by
    unfold mark
    rw [mean_const_mul, ← moment_one]
    exact mul_le_mul_of_nonneg_left h1 (R.field x)
  have h4 : covariance W.spin W.probe (R.mark x) ≤ R.f x * R.moment x 1 := by
    unfold mark
    rw [covariance_scale, covariance_comm]
    exact mul_le_mul_of_nonneg_left ((W.site_cov x).trans h1) (R.field x)
  have hc (e : E) : Continuous fun σ => R.near x e * bond (R.u e) (R.v e) σ :=
    continuous_const.mul (continuous_bond _ _)
  have h5 : covariance W.spin W.probe
      (fun σ => ∑ e, R.near x e * bond (R.u e) (R.v e) σ) ≤
        2 * ∑ e, R.near x e * R.mixed (R.u e) (R.v e) := by
    rw [covariance_sum_right W.continuous_spin W.continuous_probe _ hc, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [covariance_scale, covariance_comm, mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left ((W.bond_cov _ _).trans
      (mul_le_mul_of_nonneg_left (h2 e) zero_le_two)) (R.near_nonneg _ _)
  unfold slope drive
  rw [covariance_add W.continuous_spin W.continuous_probe
    (continuous_finsetSum Finset.univ fun e _ => hc e) (R.continuous_mark x)]
  linarith only [h3, h4, h5]

theorem taper_drop (x : V) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    R.total - (R.taper x t ht).total ≤ 2 * R.drive x := by
  let K := 2 * R.drive x
  have hk : 0 ≤ K := mul_nonneg zero_le_two (R.drive_nonneg x)
  have hd (s : ℝ) := (R.amount_deriv x s).fun_sub ((hasDerivAt_id' s).mul_const K)
  have hm : AntitoneOn (fun s => R.amount x s - s * K) (Set.Icc (-1:ℝ) 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    rw [(hd s).deriv, one_mul, sub_nonpos]
    have hu := interior_subset hs
    have hb := R.slope_cov x (show 0 ≤ s + 1 by linarith only [hu.1])
      (by linarith only [hu.2])
    rw [taper_spin, taper_probe, add_sub_cancel_right] at hb
    exact hb
  have h := hm (show t-1 ∈ Set.Icc (-1:ℝ) 0 by constructor <;> linarith)
    (Set.right_mem_Icc.mpr (by norm_num : (-1:ℝ) ≤ 0)) (sub_nonpos.mpr ht')
  dsimp only at h
  rw [amount_zero, amount_taper R x ht, zero_mul, sub_zero] at h
  change _ ≤ K
  linarith only [h, mul_nonneg ht hk]

end Rotor

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average
end
