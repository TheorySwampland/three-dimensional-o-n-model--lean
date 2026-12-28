module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Profile.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Shift.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price.Contract
import Mathlib.Tactic.FieldSimp

/-! Only the history at the chosen root is used to rule out a
quadratic atom at the origin. At any other marked radius the same
estimate controls the running maximum by a specified larger reading. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked

open Critical Filter NonGaussian StatisticalMechanics.PhaseDiagram
open Decay.Flat (mesh mesh_val mesh_vanishing)
open Reheat (profile observation distance distance_limit distance_top)
open Return (Schedule Family rowUnit)
open FirstZero.Return (Tail)
open scoped Topology

variable {D α B c : ℝ} {s : Schedule D} {E : Set ℕ} {F : Tail → FieldLaw 2} {U : Tail}

open IntegerCharge.Growth.Price (Shape envelope)

theorem shape (hF : Family s F) (hα : 0 < α) (hB : 0 < B) (hh : History s E α B)
    (hc : 0 < c) (hd : Axis s E c) (hu : E ∈ U.val) : Shape (profile (F U)) := by
  have hp := fun {x : ℝ} (hx : 0 < x) => profile_pos hF hc hd hu hx
  have ho := hF.origin U
  refine ⟨fun {_} => hp, fun {_ _} => ho.antitone, ho.continuous_profile, ?_⟩
  obtain ⟨K, _, hb⟩ := Marked.compare hF hα hB one_pos
  have ht : Tendsto (fun t : ℝ => t^α * (K * profile (F U) (1*1))) (𝓝[>] 0) (𝓝 0) := by
    have hv := (Real.continuousAt_rpow_const 0 α (.inr hα.le)).tendsto
    simpa only [Real.zero_rpow hα.ne', zero_mul] using
      ((hv.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).mul_const
        (K * profile (F U) (1*1)))
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_nonneg (sq_nonneg _) (hp ht).le
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with t ht ht'
  have ht₀ : 0 < t := ht
  refine (mul_le_mul_of_nonneg_left (hb (hh.root hu) t ht₀ ht'.le) (sq_nonneg _)).trans_eq ?_
  rw [one_div, Real.inv_rpow ht₀.le, show t^2 = t^α * t^(2-α) by
    rw [← Real.rpow_add ht₀, show α + (2-α) = 2 by ring, Real.rpow_two]]
  field_simp

theorem root_price (hF : Family s F) (hα : 0 < α) (hB : 0 < B) {b : ℝ} (hb : 0 < b) :
    ∃ K > (0:ℝ), ∀ {U : Tail}, Shape (profile (F U)) →
      ∀ {y : ℝ}, 0 < y → Root s U α B y →
        envelope (profile (F U)) y ≤ K * profile (F U) (b*y) := by
  obtain ⟨K, hK, hk⟩ := Marked.compare hF hα hB hb
  refine ⟨K, hK, ?_⟩
  intro U hs y hy hr
  obtain ⟨x, hx, hxy, he⟩ := hs.attain hy
  have ht : (y/x)^(2-α) ≤ (y/x)^2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le ((one_le_div hx).mpr hxy) (sub_le_self _ hα.le)
  have hu := (hk hr x hx hxy).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht hK.le) (hs.pos (mul_pos hb hy)).le)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hy)
  rw [he]
  refine (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans_eq ?_
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked
