module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Single.Charge
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Edge
import Mathlib.Tactic.Linarith

/-! The lattice axis converges on the chosen tail and bounds every edge outside a fixed box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Single

open Critical Collision Filter MeasureTheory QFTInfra.Foundation NonGaussian
open Collision.Ring (Gauge BoxBound factor factor_pos spinUnit link reach mem_box_reach_iff)
open Harmonic.Magnetic (mesh vanishing)
open Harmonic.Spatial (point unit unit_pos unit_zero)
open Thermal.Bond (price)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Selection.Letter.Packet.Field.Radial (System)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {Δ r ε : ℝ} {u : ℕ → ℕ} {a : ℕ → Spacing} {x y : Point 2}
variable (d : System Q Δ)

theorem charge_axis (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hf : f ≠ 0) (hu : Tendsto u atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S f) (mesh (u i))) atTop (𝓝 Q))
    (hr : 0 < r) :
    Tendsto (fun n => spinUnit (adjust (chargeUnit d) (probeUnit ν S f)) n ^ 2 *
      Threshold.axial ν (reach n r)) (map u atTop) (𝓝 (factor Δ r)) := by
  let x : Point 2 := Pi.single 0 r
  have hx : x ≠ 0 := by
    intro he
    exact hr.ne' (by simpa [x] using congrFun he 0)
  have hcell (n : ℕ) : Collision.cell (mesh n) x = Pi.single 0 (reach n r : ℤ) := by
    funext j
    by_cases hj : j = 0
    · subst j
      simp only [Collision.cell,x,Pi.single_eq_same,reach]
      exact (Int.natCast_floor_eq_floor (div_nonneg hr.le (unit_pos n).le)).symm
    simp [Collision.cell,x,hj]
  have hz (n : ℕ) : Collision.cell (mesh n) 0 = 0 := by funext j; simp [Collision.cell]
  have he : powerKernel Δ x 0 = factor Δ r := by
    simp [powerKernel,Critical.Interaction.radius,x,Pi.single_apply,Real.sqrt_sq hr.le,factor]
  rw [tendsto_map'_iff]
  simpa only [Function.comp_def,grid,hcell,hz,sub_zero,he,spinUnit,Threshold.axial] using
    charge_grid d hν hS hf (vanishing hu) hl hx

theorem charge_edge (hhi : Δ ≤ 3/4) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hf : f ≠ 0) (hu : Tendsto u atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S f) (mesh (u i))) atTop (𝓝 Q))
    (hr : 0 < r) :
    ∀ᶠ n in (price Δ hu).net, ∀ i j : Site, r ≤ dist (point n i) (point n j) →
      link ν (adjust (chargeUnit d) (probeUnit ν S f)) n i j ≤ 8 * factor Δ r := by
  have hh : factor Δ (r/2) < 8 * factor Δ r := by
    have ht : (2:ℝ) ^ (2 * Δ) < 8 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two
        (show 2 * Δ ≤ 2 by linarith only [hhi])).trans_lt (by norm_num)
    rw [factor,Real.div_rpow hr.le zero_le_two,neg_mul,Real.rpow_neg zero_le_two,
      div_inv_eq_mul,factor,neg_mul,mul_comm (r ^ _)]
    exact mul_lt_mul_of_pos_right ht (Real.rpow_pos_of_pos hr _)
  filter_upwards [(charge_axis d hν hS hf hu hl (half_pos hr)).eventually_le_const hh]
    with n hn i j hij
  have hm : i - j ∉ box (reach n (r/2)) := by
    rw [mem_box_reach_iff (half_pos hr).le]
    exact not_le.mpr ((half_lt_self hr).trans_le hij)
  exact (mul_le_mul_of_nonneg_left (Threshold.twoPoint_le_axial_of_notMem hν hm)
    (sq_nonneg _)).trans hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Single
end
