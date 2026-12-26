module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Reading
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Side.Mirror
import Mathlib.Algebra.Order.Archimedean.Basic

/-! A vanishing reading propagates to every separation greater than
half the original one by reflection Cauchy. Iterating this implication
uses only the motion of the two centers, without dilation covariance. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit

open Critical Critical.Interaction Collision Filter QFTInfra.Foundation
open Collision.Pole (tip tip_apply tip_coord)
open Collision.Split (bump bump_concentrates)
open Collision.Mirror (form point point_apply)
open Return (Tail)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {U : Tail}
  {r t : ℝ}

private noncomputable def packet (k : ℕ) (r : ℝ) (n : ℕ) : Mirror.Word :=
  ([], List.replicate k (bump ((r/2) • tip) n))

private theorem supported (k : ℕ) (hr : 0 < r) :
    ∀ᶠ n in atTop, Mirror.Supported 0 (packet k r n) := by
  have he : 0 < ((r/2) • tip) 0 := by
    simpa only [Pi.smul_apply, smul_eq_mul, tip_apply, mul_one] using half_pos hr
  filter_upwards [Side.eventually_above (bump_concentrates _) he] with n hn
  exact ⟨by simp [packet], List.forall_mem_replicate.mpr (.inr hn)⟩

private theorem packet_limit (h : Snapshot ν S z μ U) (k : ℕ) (hr : 0 < r) (ht : 0 < t) :
    Tendsto (fun n => form μ 0 (packet k r n) (packet k t n)) atTop
      (𝓝 (reading μ k 0 (((r+t)/2) • tip))) := by
  let x := (r/2) • tip
  let y := (t/2) • tip
  have he : y - point 0 x = ((r+t)/2) • tip := by
    funext i
    by_cases hi : i = 0 <;> simp [x, y, point_apply, tip_coord, hi]
    ring
  have hxy : y ≠ point 0 x :=
    sub_ne_zero.mp (he.symm ▸ smul_ne_zero (half_pos (add_pos hr ht)).ne' Pole.tip_ne_zero)
  have hl : radius (y - point 0 x) = (r+t)/2 := by
    rw [he]
    simp [radius, tip_coord, Real.sqrt_sq (half_pos (add_pos hr ht)).le]
  have hs := h.repeat_reading k hxy.symm _ _
    (Side.concentrates_reflect (bump_concentrates x) 0) (bump_concentrates y)
  rw [reading_comm, h.radial k hxy, hl] at hs
  simpa only [form, packet, List.map_replicate, List.map_nil, List.append_nil,
    List.nil_append, repeated, x, y] using hs

theorem Snapshot.reading_midpoint (h : Snapshot ν S z μ U) (k : ℕ) (hr : 0 < r) (ht : 0 < t) :
    reading μ k 0 (((r+t)/2) • tip) ^ 2 ≤
      reading μ k 0 (r • tip) * reading μ k 0 (t • tip) := by
  have hrr := packet_limit h k hr hr
  have htt := packet_limit h k ht ht
  rw [add_self_div_two] at hrr htt
  refine le_of_tendsto_of_tendsto ((packet_limit h k hr ht).pow 2) (hrr.mul htt) ?_
  filter_upwards [supported k hr, supported k ht] with n hp hq
  exact Side.form_cauchy_on h hp hq

private theorem zero_step (h : Snapshot ν S z μ U) {k : ℕ} (hr : 0 < r)
    (hz : reading μ k 0 (r • tip) = 0) (ht : r/2 < t) : reading μ k 0 (t • tip) = 0 := by
  have he := h.reading_midpoint k hr (show 0 < 2*t-r by linarith only [ht])
  rw [show (r + (2*t-r))/2 = t by ring, hz, zero_mul] at he
  exact sq_eq_zero_iff.mp (he.antisymm (sq_nonneg _))

theorem Snapshot.reading_zero (h : Snapshot ν S z μ U) {k : ℕ} (hz : unitReading μ k = 0)
    {x y : Point 2} (hxy : x ≠ y) : reading μ k x y = 0 := by
  have hs (n : ℕ) : reading μ k 0 (((3/4 : ℝ)^n) • tip) = 0 := by
    induction n with
    | zero => rw [pow_zero, one_smul]; exact hz
    | succ n ih =>
      have hp : 0 < (3/4 : ℝ)^n := by positivity
      refine zero_step h hp ih ?_
      rw [pow_succ]
      linarith only [hp]
  rw [h.radial k hxy]
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (radius_pos (sub_ne_zero.mpr hxy))
    (by norm_num : (3/4 : ℝ) < 1)
  have hp : 0 < (3/4 : ℝ)^n := by positivity
  exact zero_step h hp (hs n) ((half_lt_self hp).trans hn)

theorem Snapshot.double (h : Snapshot ν S z μ U) (hz : unitReading μ 2 = 0) : DoubleCollision μ := by
  intro x y hxy f g hf hg
  simpa only [h.reading_zero hz hxy, Complex.ofReal_zero, List.ofFn_const,
    List.replicate_succ, List.replicate_zero] using
    h.mixed_reading 2 hxy (fun _ => f) (fun _ => g) (fun _ => hf) (fun _ => hg)

theorem Sample.reading_midpoint (h : Sample ν S z μ Δ U) (k : ℕ) (hr : 0 < r) (ht : 0 < t) :
    reading μ k 0 (((r+t)/2) • tip) ^ 2 ≤
      reading μ k 0 (r • tip) * reading μ k 0 (t • tip) :=
  h.snapshot.reading_midpoint k hr ht

theorem Sample.reading_zero (h : Sample ν S z μ Δ U) {k : ℕ} (hz : unitReading μ k = 0)
    {x y : Point 2} (hxy : x ≠ y) : reading μ k x y = 0 :=
  h.snapshot.reading_zero hz hxy

theorem Sample.double (h : Sample ν S z μ Δ U) (hz : unitReading μ 2 = 0) : DoubleCollision μ :=
  h.snapshot.double hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
