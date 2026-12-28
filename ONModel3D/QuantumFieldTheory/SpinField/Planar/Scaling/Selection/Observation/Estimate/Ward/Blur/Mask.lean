module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur.Rigid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Half

/-! # Uniform mask bounds for the averaged velocities -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Equator.Trace.Difference (delta spike pair thicken loop frame)
open Stress.Fixed.Construction.Displacement renaming step → axisStep

open Equator.Trace
open Equator.Trace.Source.Local (Supported samples Probe blur blur_delta blur_sub blur_sum blur_eq)
open Discrete.Cover (Law Layout Plateau box_le horizon wordRadius pairRadius Sizes FixedRadius)
open Speed (spacing error)
open Discrete (Raw)
open Tail (points nodes pairWeight scale)
open Contact (width width_bounds)

variable {ν : Law} {D : Finset Site} {p : RealTest} {i : Separate.Test}
    {n q m M r H : ℕ} {x : Fin n → Site} {a s : Spacing} {h ξ σ t : ℝ}

open Discrete.Cover (mask unpack offsets radius word_shift_far pair_shift_far)

variable {s' K : ℝ} {k : ℕ} {z : Site} (u : Sizes a s' h m)
include u

theorem word_mask (p : Layout m (wordRadius a h) (horizon a s') x) (hn : 0 < n)
    (hr : 3*r ≤ m) (hx : ∀ i, a.val * ‖x i‖ ≤ K/4)
    (hz : z ∈ offsets a m (horizon a s') (unpack k).1) (i : Fin n) :
    |mask a m (horizon a s') hn (wordField a h r) x i k z| ≤
      (4096+12*(n:ℝ)) * (1+K/h) := by
  have hh := u.positive.trans_le u.fixed
  have hk : 0 ≤ K := by linarith only [hx i,mul_nonneg a.property.le (norm_nonneg (x i))]
  have hN := one_le_mul_of_one_le_of_one_le
    (show (1:ℝ) ≤ 4096+12*(n:ℝ) by linarith only [Nat.cast_nonneg (α := ℝ) n])
    (show (1:ℝ) ≤ 1+K/h from le_add_of_nonneg_right (by positivity))
  exact (half_layout p u.cells (word_room u)).mask_bound hn (word_plateau p hr)
    (word_far p hr) hN (fun j => triple_le hr fun _ hw => u.word_shift p hx hz i j hw)

theorem pair_mask {x : Fin 2 → Site}
    (p : Layout m (pairRadius a h x) (horizon a s') x)
    (hd : s'/4 < a.val * dist (x 1) (x 0)) (hr : 3*r ≤ m)
    (hx : ∀ i, a.val * ‖x i‖ ≤ K/4)
    (hz : z ∈ offsets a m (horizon a s') (unpack k).1) (i : Fin 2) :
    |mask a m (horizon a s') (by decide) (pairField a h r) x i k z| ≤
      (4096+12*(2:ℝ)) * (1+K/h) := by
  have hh := u.positive.trans_le u.fixed
  have hk : 0 ≤ K := by linarith only [hx i,mul_nonneg a.property.le (norm_nonneg (x i))]
  have hN := one_le_mul_of_one_le_of_one_le
    (show (1:ℝ) ≤ 4096+12*(2:ℝ) by norm_num)
    (show (1:ℝ) ≤ 1+K/h from le_add_of_nonneg_right (by positivity))
  exact (half_layout p u.cells (pair_room u hd)).mask_bound _ (pair_plateau p u.outer hr)
    (pair_far p u.outer hr) hN (fun j => triple_le hr fun _ hw => u.pair_shift p hx hz i j hw)

theorem word_mask_far (p : Layout m (wordRadius a h) (horizon a s') x) (hn : 0 < n)
    (hr : 3*r ≤ m) (hx : ∀ i, a.val * ‖x i‖ ≤ K/4)
    (hz : z ∈ offsets a m (horizon a s') (unpack k).1)
    (hK : K ≤ radius a (unpack k).1) (i : Fin n) :
    |mask a m (horizon a s') hn (wordField a h r) x i k z| ≤ 4096+12*(n:ℝ) :=
  (half_layout p u.cells (word_room u)).mask_bound hn (word_plateau p hr)
    (word_far p hr) (by linarith only [Nat.cast_nonneg (α := ℝ) n])
    (fun j => triple_le hr fun w _ => word_shift_far _ hx hz hK i j w)

theorem pair_mask_far {x : Fin 2 → Site}
    (p : Layout m (pairRadius a h x) (horizon a s') x)
    (hd : s'/4 < a.val * dist (x 1) (x 0)) (hr : 3*r ≤ m)
    (hx : ∀ i, a.val * ‖x i‖ ≤ K/4)
    (hz : z ∈ offsets a m (horizon a s') (unpack k).1)
    (hK : K ≤ radius a (unpack k).1) (i : Fin 2) :
    |mask a m (horizon a s') (by decide) (pairField a h r) x i k z| ≤ 4096+12*(2:ℝ) :=
  (half_layout p u.cells (pair_room u hd)).mask_bound _ (pair_plateau p u.outer hr)
    (pair_far p u.outer hr) (by norm_num)
    (fun j => triple_le hr fun w _ => pair_shift_far _ _ hx hz hK i j w)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur
end
