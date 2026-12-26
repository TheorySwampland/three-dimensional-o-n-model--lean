module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Output.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Output.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal.Algebra
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.TopPair.Far

/-! The empty contraction has only the balanced remote allocation.
The three products in this allocation converge to the same square,
so their signed combination tends to zero. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Output

open Collision Filter QFTInfra.Foundation
open Collision.Signal (clean_empty balanced)
open Pole (tip)
open List (replicate)
open Collision.Projection (remoteWeight lead tail)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Γ : Ring.Gauge} {Δ : ℝ}
    {q : Cycle} {k : ℕ}

private theorem empty_column_at (h : SelectedAt ν S z μ Γ q) (d : ℕ) (c : Bool) (i : ℕ) (hi : i ≤ d) :
    Tendsto (fun R : ℝ => continuumAt q.main ν z Γ R [] [] c i (d-i) d) q.far (𝓝 (unitReading μ d)) := by
  let P := replicate i (0 : Point 2) ++ replicate (d-i) tip
  have hl : P.length = d := by simp only [P, List.length_append, List.length_replicate]; omega
  have hp (x : Point 2) (hx : x ∈ P) : ‖x‖ ≤ 2 := by
    rcases List.mem_append.mp hx with hx | hx
    · rw [List.eq_of_mem_replicate hx,norm_zero]
      exact zero_le_two
    · rw [List.eq_of_mem_replicate hx,Pole.tip_norm]
      exact one_le_two
  refine (TopPair.far_at h (P := fun _ : ℝ => P) tendsto_id
    (Eventually.of_forall fun _ => hl) (Eventually.of_forall fun _ => hp)).congr fun R => ?_
  simp [continuumAt, Replica.tags, P]

theorem empty_zero_at (h : SelectedAt ν S z μ Γ q) (hd : Terminal.Degree (unitReading μ) (k+2))
    {s : ℝ} (hs : s ≠ 0) :
    Tendsto (fun R : ℝ => emptyAt q.main ν z Γ k s R) q.far (𝓝 0) := by
  have ht (i j : ℕ) (hi : i ≤ 2) (hj : j ≤ 2) :=
    (empty_column_at h (k+2) true i (by omega)).mul
      (empty_column_at h (k+2) false j (by omega))
  have hb' := (((ht 1 1 (by decide) (by decide)).const_mul 2).sub
    (ht 0 2 (by decide) le_rfl)).sub (ht 2 0 le_rfl (by decide))
  have he := (hb'.const_mul (remoteWeight (k+2))).const_mul (Projection.coefficient k)
  have hcancel (u : ℝ) : 2 * (u * u) - u * u - u * u = 0 := by ring
  rw [hcancel, mul_zero, mul_zero] at he
  refine he.congr' ?_
  filter_upwards [(eventually_ge_atTop (10 : ℝ)).filter_mono q.far_le] with R hr
  have hz (c : Bool) (i j : ℕ) (hne : i+j ≠ k+2) :
      continuumAt q.main ν z Γ R [] [] c i j (k+2) = 0 :=
    neutral_at q.main h.toSeparatedBound Γ hr clean_empty c i j (k+2) (by simpa [Replica.tags] using hne)
  rw [emptyAt, contract_cap_at h.toSampleAt hd hr clean_empty (lead s) (tail s), balanced hs hz]
  rfl

theorem empty_zero (h : Selected ν S z μ Δ q) (hd : Terminal.Degree (unitReading μ) (k+2))
    {s : ℝ} (hs : s ≠ 0) :
    Tendsto (fun R : ℝ => empty q.main ν z Δ k s R) q.far (𝓝 0) :=
  empty_zero_at h.general hd hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Output
