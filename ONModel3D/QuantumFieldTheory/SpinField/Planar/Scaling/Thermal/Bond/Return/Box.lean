module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Return.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Deficit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Row
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Edge
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Position
import Mathlib.Tactic.FieldSimp

/-! The box and edge estimates along a single realizing sequence.
The bound for a whole box uses a common axial density at all large
integer radii and the actual two-point limit at its outer radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Collision Filter MeasureTheory QFTInfra.Foundation NonGaussian
open Collision.Ring (Gauge BoxBound factor factor_pos spinUnit link reach mem_box_reach_iff)
open Harmonic.Magnetic (mesh vanishing)
open Harmonic.Spatial (point unit unit_pos unit_zero)
open Crossing (Spectrum)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {Δ r : ℝ} {μ : Spectrum} {u : ℕ → ℕ} {hS : IsRawField S}

/-- Use the power price only on the dyadic tail that realizes the law. -/
def price (Δ : ℝ) (hu : Tendsto u atTop atTop) : Gauge :=
  { Ring.homogeneous Δ with net := map u atTop, late := hu }

theorem Radial.charge_axis (d : Radial Q Δ μ) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hf : f ≠ 0) (hu : Tendsto u atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S f) (mesh (u i))) atTop (𝓝 Q))
    (hr : 0 < r) :
    Tendsto (fun n => spinUnit (adjust d.chargeUnit (probeUnit ν S f)) n ^ 2 *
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
    d.charge_grid hν hS hf (vanishing hu) hl hx

theorem Radial.charge_edge (d : Radial Q Δ μ) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hf : f ≠ 0) (hu : Tendsto u atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S f) (mesh (u i))) atTop (𝓝 Q))
    (hr : 0 < r) :
    ∀ᶠ n in (price Δ hu).net, ∀ i j : Site, r ≤ dist (point n i) (point n j) →
      link ν (adjust d.chargeUnit (probeUnit ν S f)) n i j ≤ 8 * factor Δ r := by
  have hh : factor Δ (r/2) < 8 * factor Δ r := by
    have ht : (2:ℝ) ^ (2 * Δ) < 8 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two
        (show 2 * Δ ≤ 2 by linarith only [d.upper])).trans_lt (by norm_num)
    rw [factor,Real.div_rpow hr.le zero_le_two,neg_mul,Real.rpow_neg zero_le_two,
      div_inv_eq_mul,factor,neg_mul,mul_comm (r ^ _)]
    exact mul_lt_mul_of_pos_right ht (Real.rpow_pos_of_pos hr _)
  filter_upwards [(d.charge_axis hν hS hf hu hl (half_pos hr)).eventually_le_const hh]
    with n hn i j hij
  have hm : i - j ∉ box (reach n (r/2)) := by
    rw [mem_box_reach_iff (half_pos hr).le]
    exact not_le.mpr ((half_lt_self hr).trans_le hij)
  exact (mul_le_mul_of_nonneg_left (Threshold.twoPoint_le_axial_of_notMem hν hm)
    (sq_nonneg _)).trans hn

theorem Recovers.charge_box (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (d : Radial Q Δ μ) (hu : Tendsto u atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S f) (mesh (u i))) atTop (𝓝 Q)) :
    BoxBound ν (adjust d.chargeUnit (probeUnit ν S f)) (price Δ hu) := by
  obtain ⟨c,hc,hden⟩ := h.axial_density hν hf
  refine ⟨2/c, by positivity, fun r hr => ?_⟩
  have ht : Tendsto (fun n => reach n r) (map u atTop) atTop := by
    rw [tendsto_map'_iff]
    simpa only [Function.comp_def,reach,div_eq_mul_inv,Reheat.distance] using!
      Reheat.distance_top (vanishing hu) hr
  have hp := factor_pos Δ hr
  filter_upwards [ht.eventually hden,ht.eventually_gt_atTop 0,
    (d.charge_axis hν hS hf hu hl hr).eventually_le_const
      (show factor Δ r < 2 * factor Δ r by linarith only [hp])] with n hd hn ha
  let R := reach n r
  let z := spinUnit (adjust d.chargeUnit (probeUnit ν S f)) n
  have hR : 0 < (R : ℝ) := Nat.cast_pos.mpr hn
  have he : (R : ℝ) ≤ r / unit n := Nat.floor_le (div_pos hr (unit_pos _)).le
  have hh := (mul_le_mul_of_nonneg_left hd (sq_nonneg z)).trans ha
  have hb : z^2 * boxSum ν R ≤ (2/c) * (R:ℝ)^3 * factor Δ r := by
    change z^2 * (c * (boxSum ν R / (R:ℝ)^3)) ≤ 2 * factor Δ r at hh
    field_simp at hh ⊢
    linarith only [hh]
  calc
    _ = unit n ^ 3 * (z ^ 2 * boxSum ν R) := by rw [mul_assoc]
    _ ≤ unit n ^ 3 * ((2/c) * (R:ℝ)^3 * factor Δ r) :=
      mul_le_mul_of_nonneg_left hb (pow_pos (unit_pos _) 3).le
    _ = (2/c) * ((R:ℝ) * unit n)^3 * factor Δ r := by ring
    _ ≤ (2/c) * r^3 * factor Δ r := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos hR (unit_pos _)).le
        ((le_div_iff₀ (unit_pos _)).mp he) 3) (by positivity)) hp.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
end
