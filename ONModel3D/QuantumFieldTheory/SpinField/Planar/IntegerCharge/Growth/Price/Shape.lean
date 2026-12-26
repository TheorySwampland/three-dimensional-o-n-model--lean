module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price.Contract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price.Rescale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price.Singular

/-! The true radial reading is positive at separated points. The
record exponent controls the small end of its quadratic envelope.
All constants in this bound are common to the chosen family. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price

open Filter
open Scaling.FirstZero.Return (Tail)
open scoped Topology

variable {ν : History.State} (A : Sample.Family ν) {U : Tail}

theorem shape (he : A.E ∈ U.val) : Shape (profile A U) := by
  refine ⟨fun {_} hr => profile_pos A he hr,fun {_ _} => profile_anti A U,
    fun {_} => profile_continuous A U,?_⟩
  obtain ⟨C,hC,hb⟩ := local_bound A
  have hη := A.records.positive
  have ht : Tendsto (fun t : ℝ => t^A.η * C) (𝓝[>] 0) (𝓝 0) := by
    have hc := (Real.continuousAt_rpow_const 0 A.η (Or.inr hη.le)).tendsto
    simpa only [Real.zero_rpow hη.ne',zero_mul] using
      ((hc.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).mul_const C)
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_nonneg (sq_nonneg _) (profile_pos A he ht).le
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with t ht ht'
  have hp : 0 < t := ht
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hb he hp ht'.le)
    (Real.rpow_nonneg hp.le A.η))
  rw [← mul_assoc,← Real.rpow_add hp,show A.η + (2-A.η) = 2 by ring,Real.rpow_two]

theorem unit_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {U : Tail}, A.E ∈ U.val → envelope (profile A U) 1 ≤ C := by
  obtain ⟨C,hC,hb⟩ := local_bound A
  refine ⟨C,hC,fun he => ?_⟩
  simpa only [Real.one_rpow,one_mul] using
    (shape A he).price_le A.records.positive hC (fun _ ht => hb he ht) zero_lt_one le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price
