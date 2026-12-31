module

public import ONModel3D.StatisticalMechanics.Cylinder.Torque.Deviation
import Mathlib.Tactic

/-! Translation of a box sum. For a local error, one step in a coordinate
direction costs only the two opposite faces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Torque

open Finset MeasureTheory
open Typical (cube mem_cube)
open Blocks (face point)
open Conditional (Bound)
open FixedCenter.Large.Spectrum (step)

variable {X Ω : Type} [AddCommGroup X] [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] [CompactSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K J : ℝ} {p : Site →+ X} {k n : ℕ}

def jump (F : X → Ω → ℝ) (i x : X) (σ : Ω) : ℝ := F i σ - F (i+x) σ

theorem jump_add {F : X → Ω → ℝ} {i x y : X} (hx : Bound μ (jump F i x) K)
    (hy : Bound μ (jump F (i+x) y) J) :
    Bound μ (jump F i (x+y)) (K+J) := by
  have he : jump F i (x+y) = (fun σ => jump F i x σ + jump F (i+x) y σ) := by
    funext σ
    simp only [jump, add_assoc, sub_add_sub_cancel]
  rw [he]
  exact hx.add hy

theorem jump_nsmul {F : X → Ω → ℝ} {x : X} (h : ∀ i, Bound μ (jump F i x) K)
    (i : X) (l : ℕ) : Bound μ (jump F i (l • x)) (l*K) := by
  induction l with
  | zero =>
    have he : jump F i (0 • x) = (fun _ => 0) := by funext σ; simp [jump]
    rw [he, Nat.cast_zero, zero_mul]
    exact Bound.of_abs μ continuous_const le_rfl (by simp)
  | succ l ih =>
    rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul]
    exact jump_add ih (h _)

theorem jump_cube {F : X → Ω → ℝ} (h : ∀ i d, Bound μ (jump F i (step p d)) K)
    (i : X) {u : Site} (hu : u ∈ cube n) : Bound μ (jump F i (p u)) (3 * n * K) := by
  let l (d : Fin 3) := (u d).toNat
  have hl (d : Fin 3) : (l d : ℤ) = u d ∧ l d ≤ n := by
    have := mem_cube.mp hu d
    unfold l
    omega
  have he : p u = l 0 • step p 0 + l 1 • step p 1 + l 2 • step p 2 := by
    unfold step
    rw [← map_nsmul, ← map_nsmul, ← map_nsmul, ← map_add, ← map_add]
    refine congrArg p ?_
    funext d
    fin_cases d <;> simp [(hl 0).1, (hl 1).1, (hl 2).1]
  have hh (j : X) (d : Fin 3) : Bound μ (jump F j (l d • step p d)) (n * K) :=
    (jump_nsmul (fun a => h a d) j (l d)).mono
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hl d).2) (h j d).nonneg)
  rw [he]
  exact (jump_add (jump_add (hh i 0) (hh _ 1)) (hh _ 2)).mono (by linarith)

variable [DecidableEq X]

def total (p : Site →+ X) (k : ℕ) (f : X → Ω → ℝ) (i : X) (σ : Ω) :=
  ∑ j ∈ Blocks.box p i k, f j σ

omit [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [CompactSpace Ω] in
theorem total_shift (p : Site →+ X) (k : ℕ) (f : X → Ω → ℝ) (i x : X) (σ : Ω) :
    total p k f (i+x) σ = ∑ j ∈ Blocks.box p i k, f (j+x) σ := by
  simp only [total, Blocks.box, sum_map, Equiv.toEmbedding_apply, Equiv.coe_addLeft]
  exact sum_congr rfl fun j _ => by rw [add_right_comm i x j]

omit [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [CompactSpace Ω] in
theorem jump_face (hi : Set.InjOn p (cube k : Set Site)) (f : X → Ω → ℝ)
    (i : X) (d : Fin 3) (σ : Ω) :
    jump (total p k f) i (step p d) σ =
      ∑ y ∈ face k d, (f (i + p (point d y 0)) σ - f (i + p (point d y k)) σ) := by
  have he := Blocks.telescope hi i d (fun j => f j σ)
  rw [jump, total_shift, total]
  simp only [sum_sub_distrib] at he ⊢
  linarith only [he]

theorem surface (hi : Set.InjOn p (cube k : Set Site)) {f : X → Ω → ℝ}
    (hf : ∀ j, Bound μ (f j) K) (i : X) (d : Fin 3) :
    Bound μ (jump (total p k f) i (step p d)) (k^2 * (2 * K)) := by
  rw [show jump (total p k f) i (step p d) = _ from funext (jump_face hi f i d)]
  refine (sum_bound (face k d) (fun y σ =>
      f (i + p (point d y 0)) σ - f (i + p (point d y k)) σ)
    (fun y _ => (hf _).sub (hf _))).mono ?_
  rw [Blocks.face_card, Nat.cast_pow, two_mul]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Torque
end
