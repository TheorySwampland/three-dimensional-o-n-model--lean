module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Single.Axis
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Position
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Use the common axial density bound from the twist estimate on this same tail to control the full box. -/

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

theorem charge_box (hS : IsRawField S) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (hu : Tendsto u atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S f) (mesh (u i))) atTop (𝓝 Q)) :
    BoxBound ν (adjust (chargeUnit d) (probeUnit ν S f)) (price Δ hu) := by
  obtain ⟨_,hg⟩ := Equator.Rigid.Growth.of_twist hν Current.bounded_twist
  obtain ⟨c,hc,hden⟩ := hg.anchor
  refine ⟨2/c, by positivity, fun r hr => ?_⟩
  have ht : Tendsto (fun n => reach n r) (map u atTop) atTop := by
    rw [tendsto_map'_iff]
    simpa only [Function.comp_def,reach,div_eq_mul_inv,Thermal.Reheat.distance] using!
      Thermal.Reheat.distance_top (vanishing hu) hr
  have hp := factor_pos Δ hr
  filter_upwards [ht.eventually (eventually_atTop.mpr ⟨1,hden⟩),ht.eventually_gt_atTop 0,
    (charge_axis d hν hS hf hu hl hr).eventually_le_const
      (show factor Δ r < 2 * factor Δ r by linarith only [hp])] with n hd hn ha
  let R := reach n r
  let z := spinUnit (adjust (chargeUnit d) (probeUnit ν S f)) n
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Single
end
