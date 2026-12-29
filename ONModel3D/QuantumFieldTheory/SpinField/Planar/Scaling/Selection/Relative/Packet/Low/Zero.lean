module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Volume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Above three halves a potential with zero root gradient has zero
total covariance. The outer report loses its energy at the inner
sphere and gains only the square root of the volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low

open Critical MeasureTheory Filter Stress Reference Meet.Reading Finset
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Letter.Packet.Field Letter.Packet.Field.Plane.Vertex
open Letter.Packet.Field.Low (Observation Outer)
open Letter.Packet.Field.Plane (lift lift_norm partialSum pair)
open LocalTest (regular)
open Meet.Restart.Layer (region gradient shiftMap shiftMap_add shift_preserves)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open scoped Topology RealInnerProductSpace Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {x : regular v.fixed} {z : space Q Δ}

theorem Leading.zero (h : Leading v x d z) (h₀ : 3/2 < d) (hd : d < 3)
    (he : Outer v) (hj : Joint Q) (a : Observation v d z)
    (hz : gradient v.homogeneous v.estimates 0 x = 0) : HasSum (pair v x x) 0 := by
  have hp : 0 ≤ d := by linarith only [h₀]
  obtain ⟨C,hC,hc⟩ := h.decay hp hd he hj a
  have hs : Summable (fun i => |pair v x x i|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hc
      ((Susceptibility.lattice_sum (p := 2*d) (by linarith only [h₀])).mul_left C)
  have ht := hs.of_abs.hasSum
  obtain ⟨f,hf⟩ := table v x
  obtain ⟨B,hB,hb⟩ := h.screen_decay hp hd he hj hf
  let T := ∑' i, |pair v x x i|
  have hT : 0 ≤ T := tsum_nonneg fun _ => abs_nonneg _
  have hl : Tendsto (fun D : ℕ => B * Real.sqrt (8*T) * ((D:ℝ)+1)^(-(d-3/2))) atTop (𝓝 0) := by
    have hu := ((tendsto_rpow_neg_atTop (sub_pos.mpr h₀)).comp
      (tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop (R := ℝ)))).const_mul
        (B * Real.sqrt (8*T))
    rwa [mul_zero] at hu
  have hg : Tendsto (fun D => ⟪screen (v := v) hj f D,
      lift v (region v.fixed v.homogeneous x D).val⟫) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hl
    filter_upwards [hb] with D hD
    have hr : ‖(region v.fixed v.homogeneous x D).val‖ ≤
        Real.sqrt (8*T) * ((D:ℝ)+1)^(3/2:ℝ) := by
      have hn : (0:ℝ) ≤ ((D:ℝ)+1)^(3/2:ℝ) := Real.rpow_nonneg (by positivity) _
      refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hn)
      have hq : (((D:ℝ)+1)^(3/2:ℝ))^2 = ((D:ℝ)+1)^3 := by
        rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity),← Real.rpow_natCast]
        norm_num
      rw [mul_pow,Real.sq_sqrt (by positivity),hq]
      refine (region_norm v x D).trans ?_
      refine (mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ fun _ _ => abs_nonneg _)
        (by positivity)).trans_eq ?_
      ring
    refine (norm_inner_le_norm _ _).trans
      ((mul_le_mul hD ((lift_norm v _).trans hr) (norm_nonneg _) (by positivity)).trans_eq ?_)
    rw [show -(d-3/2) = -d + 3/2 by ring,Real.rpow_add (by positivity)]
    ring
  have hh := (balance hj hz hf).add hg
  rw [add_zero] at hh
  have hk : Tendsto (fun D => ∑ i ∈ box D, pair v x x i) atTop (𝓝 0) := by
    refine hh.congr fun D => ?_
    rw [sub_add_cancel,region_pair]
  rwa [tendsto_nhds_unique (ht.comp boxes) hk] at ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low
end
