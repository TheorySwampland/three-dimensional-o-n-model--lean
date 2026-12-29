module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit.Point.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Length
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Row
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Position
import Mathlib.Tactic.FieldSimp

/-! A fixed physical radius eventually lies inside the mass cutoff.
The row density comparison is applied at the outer radius of that
very box, where the normalized axial pair has already converged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian
open QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open Collision.Ring (spinUnit link factor reach)
open Harmonic.Spatial (index point unit unit_pos)
open Length.Return (Path Active Control)
open Reheat (Realization)
open Bond (price)
open scoped Topology

open Collision.Ring (factor_pos factor_antitone avg cube mem_box_reach_iff)
open Critical.Drop (axial)
open Length.Return (distance_eq sum_link)
open Decay.Flat (mesh_vanishing)

namespace Reading

variable {μ : Path} {w : UnitFn} {u : ℕ → ℕ} {Δ r η c C : ℝ}
    {b : ℕ → Length.Band}

theorem edge (h : Reading μ w Δ u) (hu : Δ ≤ 3/4) (hr : 0 < r) :
    ∀ᶠ n in map u atTop, ∀ i j : Site, r ≤ dist (point n i) (point n j) →
      link (μ n) w n i j ≤ 8 * factor Δ r := by
  have hh : factor Δ (r/2) < 8 * factor Δ r := by
    have ht : (2:ℝ) ^ (2 * Δ) < 8 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two
        (show 2 * Δ ≤ 2 by linarith only [hu])).trans_lt (by norm_num)
    rw [factor,Real.div_rpow hr.le zero_le_two,neg_mul,Real.rpow_neg zero_le_two,
      div_inv_eq_mul,factor,neg_mul,mul_comm (r ^ _)]
    exact mul_lt_mul_of_pos_right ht (Real.rpow_pos_of_pos hr _)
  filter_upwards [(h.axis (half_pos hr)).eventually_le_const hh]
    with n hn i j hij
  have hm : i - j ∉ box (reach n (r/2)) := by
    rw [mem_box_reach_iff (half_pos hr).le]
    exact not_le.mpr ((half_lt_self hr).trans_le hij)
  obtain ⟨k,hk⟩ : ∃ k, reach n (r/2) < ((i-j) k).natAbs := by
    by_contra! h
    exact hm (Fintype.mem_piFinset.mpr fun k => Finset.mem_Icc.mpr (by specialize h k; omega))
  have ha := (h.free n).regular
  exact (mul_le_mul_of_nonneg_left ((ha.le_axial (i-j) k).trans (ha.axial_antitone hk.le))
    (sq_nonneg (spinUnit w n))).trans hn

private theorem boxes (h : Reading μ w Δ u)
    (hg : Reheat.Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (hb : ∀ n, μ (u n) = XY.freeState (b n))
    (hv : Tendsto (fun i => (2 : ℝ)^(u i) * m (b i)) atTop (𝓝 0)) :
    Length.Return.BoxBound μ w (price Δ h.late) := by
  obtain ⟨N,c,_,hc,hden⟩ := hg.density hη hc
  refine ⟨2/c, by positivity, fun r hr => ?_⟩
  change ∀ᶠ n in map u atTop, _
  rw [eventually_map]
  have hw := hv.const_mul r
  rw [mul_zero] at hw
  have ht := Reheat.distance_top (mesh_vanishing h.late) hr
  simp only [distance_eq] at ht
  have hp := factor_pos Δ hr
  filter_upwards [hw.eventually_le_const zero_lt_one,ht.eventually_ge_atTop N, ht.eventually_gt_atTop 0,
    ((h.axis hr).comp (show Tendsto u atTop (map u atTop) from le_rfl)).eventually_le_const
      (show factor Δ r < 2 * factor Δ r by linarith only [hp])] with n hn' hN hn ha
  let R := reach (u n) r
  let t := spinUnit w (u n)
  have hR : 0 < (R : ℝ) := Nat.cast_pos.mpr hn
  have he : (R : ℝ) ≤ r / unit (u n) := Nat.floor_le (div_pos hr (unit_pos _)).le
  have hm : (R : ℝ) * m (b n) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right he (m_nonneg (Length.in_band (b n).property))).trans ?_
    simpa only [unit,div_inv_eq_mul,mul_assoc] using hn'
  have hd := hden _ (b n).property R hN hm
  rw [← hb n] at hd
  have hh := (mul_le_mul_of_nonneg_left hd (sq_nonneg t)).trans ha
  have hb : t^2 * boxSum (μ (u n)) R ≤ (2/c) * (R:ℝ)^3 * factor Δ r := by
    change t^2 * (c * (boxSum (μ (u n)) R / (R:ℝ)^3)) ≤ 2 * factor Δ r at hh
    field_simp at hh ⊢
    linarith only [hh]
  calc
    _ = unit (u n) ^ 3 * (t ^ 2 * boxSum (μ (u n)) R) := by rw [mul_assoc]
    _ ≤ unit (u n) ^ 3 * ((2/c) * (R:ℝ)^3 * factor Δ r) :=
      mul_le_mul_of_nonneg_left hb (pow_pos (unit_pos _) 3).le
    _ = (2/c) * ((R:ℝ) * unit (u n))^3 * factor Δ r := by ring
    _ ≤ (2/c) * r^3 * factor Δ r := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos hR (unit_pos _)).le
        ((le_div_iff₀ (unit_pos _)).mp he) 3) (by positivity)) hp.le

theorem row (h : Reading μ w Δ u)
    (hg : Reheat.Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (hb : ∀ n, μ (u n) = XY.freeState (b n))
    (hv : Tendsto (fun i => (2 : ℝ)^(u i) * m (b i)) atTop (𝓝 0))
    (hl : 0 < Δ) :
    ∃ D : ℝ, 0 < D ∧ ∀ r : ℝ, 0 < r → ∀ᶠ n in map u atTop,
      ∀ x : Point 2, ∀ i ∈ cube n x r, avg n x r (link (μ n) w n i) ≤ D * factor Δ r := by
  obtain ⟨D,hD,hbox⟩ := boxes h hg hη hc hb hv
  refine ⟨D * 4^3, by positivity,fun r hr => ?_⟩
  have h₄ : 0 < 4*r := by positivity
  filter_upwards [(Ring.cube_near hr).filter_mono h.late,hbox _ h₄] with n hnear hn x i hi
  have hd (j : Site) (hj : j ∈ cube n x r) : dist (point n i) (point n j) ≤ 4*r :=
    (dist_triangle_right _ _ x).trans
      ((add_le_add (hnear x i hi) (hnear x j hj)).trans_eq (by ring))
  have hu := mul_le_mul_of_nonneg_left (sum_link (h.free n) w h₄.le hd) (pow_pos (unit_pos n) 3).le
  rw [← mul_assoc] at hu
  refine Ring.avg_le_of_scaled_sum hr (mul_nonneg (by positivity) (factor_pos Δ hr).le) ?_
  have hf := factor_antitone hl hr (show r ≤ 4*r by linarith only [hr])
  exact (hu.trans hn).trans ((mul_le_mul_of_nonneg_left hf
    (mul_nonneg hD.le (pow_pos h₄ 3).le)).trans_eq (by ring))

end Reading

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit
end
