module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.General
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Row
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Row
import Mathlib.Tactic.FieldSimp

/-! Near-diagonal links are summed on each mesh with its own free state.
The quartering estimate for the common gauge is independent of the state. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Test

open Collision Filter NonGaussian QFTInfra.Foundation
open Harmonic.Spatial (point unit unit_pos)
open Collision.Ring (avg link cube cube_card_upper avg_le_of_scaled_sum card_near_le cube_card_box)
open Collision.Projection (probeSites)
open Collision.Probe (near row_zero)
open scoped Topology

variable {ν : Path} {z : UnitFn} {Γ : Ring.Gauge}

theorem link_nonneg_at (hν : ∀ n, Active (ν n)) (z : UnitFn) (n : ℕ) (i j : Site) :
    0 ≤ link (ν n) z n i j :=
  mul_nonneg (sq_nonneg _) ((hν n).twoPoint_nonneg _)

theorem near_row_bound_at (hν : ∀ n, Active (ν n))
    (hbox : BoxBound ν z Γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in Γ.net,
      ∀ (x : Point 2) (i : Site),
        avg n x r (fun j => if dist (point n i) (point n j) ≤ δ then link (ν n) z n i j + 1 else 0) ≤
          C * (δ ^ 3 / r ^ 3) * (Γ.rate δ + 1) := by
  obtain ⟨C, hC, hbox⟩ := hbox
  refine ⟨max C 27, hC.trans_le (le_max_left _ _), ?_⟩
  intro r hr δ hδ
  have hf := Γ.pos hδ
  filter_upwards [hbox _ hδ, (cube_card_upper hδ).filter_mono Γ.late] with n hn hc x i
  let U := (cube n x r).filter (fun j => dist (point n i) (point n j) ≤ δ)
  have hd (j : Site) (hj : j ∈ U) : dist (point n i) (point n j) ≤ δ :=
    (Finset.mem_filter.mp hj).2
  have hunit := (pow_pos (unit_pos n) 3).le
  have hu := mul_le_mul_of_nonneg_left (Return.sum_link (hν n) z hδ.le hd) hunit
  rw [← mul_assoc] at hu
  have hcard : unit n ^ 3 * U.card ≤ 27 * δ ^ 3 := by
    refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_near_le hδ.le hd)) hunit).trans ?_
    rw [← cube_card_box n x δ]
    exact hc x
  refine avg_le_of_scaled_sum hr (by positivity) ?_
  rw [← Finset.sum_filter, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, mul_add]
  refine (add_le_add (hu.trans hn) hcard).trans ?_
  have hm : C * Γ.rate δ + 27 ≤ max C 27 * (Γ.rate δ + 1) := by
    rw [mul_add, mul_one]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hf.le) (le_max_right _ _)
  calc
    _ = δ ^ 3 * (C * Γ.rate δ + 27) := by ring
    _ ≤ δ ^ 3 * (max C 27 * (Γ.rate δ + 1)) :=
      mul_le_mul_of_nonneg_left hm (pow_pos hδ _).le
    _ = _ := by field_simp

theorem near_small_at (h : Control ν z Γ) (hb : BoxBound ν z Γ)
    (W : Peak.Windows) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in Γ.net,
      (∑ ij ∈ near W n δ, (link (ν n) z n ij.1 ij.2 + 1)) / (probeSites W n).card ^ 2 ≤ ε := by
  obtain ⟨C,_,hc⟩ := near_row_bound_at h.free hb
  filter_upwards [self_mem_nhdsWithin, (row_zero h.anti h.quarter C W.r).eventually_le_const hε] with δ hδ he
  filter_upwards [hc W.r W.pos δ hδ] with n hn
  rw [near, Finset.sum_filter, Finset.sum_product, sq, div_mul_eq_div_div, Finset.sum_div]
  change avg n W.g W.r (fun i => avg n W.g W.r fun j =>
    if dist (point n i) (point n j) ≤ δ then link (ν n) z n i j + 1 else 0) ≤ ε
  exact Ring.avg_le_of_forall fun i _ => (hn W.g i).trans he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Test
