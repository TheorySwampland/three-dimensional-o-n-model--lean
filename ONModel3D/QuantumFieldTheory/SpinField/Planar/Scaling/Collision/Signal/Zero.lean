module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal.Algebra
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak.Far

/-! The empty contraction has only the balanced remote allocation.
The three products in this allocation converge to the same square,
so their signed combination tends to zero. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal

open Filter QFTInfra.Foundation
open Pole (tip)
open List (replicate)
open Collision.Projection (coefficient remoteWeight lead tail)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {b : ℕ → ℝ} {k : ℕ}

private theorem empty_column (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hb : CollisionLaw μ Δ b) (d : ℕ) (c : Bool) (i : ℕ) (hi : i ≤ d) :
    Tendsto (fun R : ℝ => continuum ν z Δ R [] [] c i (d-i) d) atTop (𝓝 (b d)) := by
  let P := replicate i (0 : Point 2) ++ replicate (d-i) tip
  have hl : P.length = d := by simp only [P, List.length_append, List.length_replicate]; omega
  have hp (x : Point 2) (hx : x ∈ P) : ‖x‖ ≤ 2 := by
    rcases List.mem_append.mp hx with hx | hx
    · rw [List.eq_of_mem_replicate hx,norm_zero]
      exact zero_le_two
    · rw [List.eq_of_mem_replicate hx,Pole.tip_norm]
      exact one_le_two
  refine (Peak.far h hg hb (P := fun _ : ℝ => P) tendsto_id
    (Eventually.of_forall fun _ => hl) (Eventually.of_forall fun _ => hp)).congr fun R => ?_
  simp [continuum, Replica.tags, P]

theorem empty_zero (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hb : CollisionLaw μ Δ b) (hd : Terminal.Degree b (k+2)) {s : ℝ} (hs : s ≠ 0) :
    Tendsto (fun R : ℝ => empty ν z Δ k s R) atTop (𝓝 0) := by
  have ht (i j : ℕ) (hi : i ≤ 2) (hj : j ≤ 2) :=
    (empty_column h hg hb (k+2) true i (by omega)).mul
      (empty_column h hg hb (k+2) false j (by omega))
  have hb' := (((ht 1 1 (by decide) (by decide)).const_mul 2).sub
    (ht 0 2 (by decide) le_rfl)).sub (ht 2 0 le_rfl (by decide))
  have he := (hb'.const_mul (remoteWeight (k+2))).const_mul (coefficient k)
  rw [show 2 * (b (k+2) * b (k+2)) - b (k+2) * b (k+2) - b (k+2) * b (k+2) = 0 by ring,
    mul_zero, mul_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_ge_atTop (10 : ℝ)] with R hr
  have hz (c : Bool) (i j : ℕ) (hne : i+j ≠ k+2) :
      continuum ν z Δ R [] [] c i j (k+2) = 0 :=
    neutral h.toRegular hg hr clean_empty c i j (k+2) (by simpa [Replica.tags] using hne)
  rw [empty, contract_cap h hg hb hd hr clean_empty (lead s) (tail s), balanced hs hz]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal
