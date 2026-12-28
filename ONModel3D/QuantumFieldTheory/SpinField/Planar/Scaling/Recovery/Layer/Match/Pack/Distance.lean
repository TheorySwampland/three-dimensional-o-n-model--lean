module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Stair.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Rounding physical centers to lattice sites. We allow a
half-unit rounding error in the support and at both endpoints of
a separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Pack

open StatisticalMechanics QFTInfra.Foundation Critical
open Scaling.Equator.Window.Prediction (gap gap_cast)
open Stress.Fixed.Construction.Mesh.Root (embed phase nearest)
open Stress.Fixed.Construction.Mesh.Height (phase_bound embed_norm)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)

def anchor (l : ℕ) (p : Point 2) := nearest ((width l:ℝ) • p)

def radius (l : ℕ) (s : ℝ) := ⌈(width l:ℝ)*s⌉₊ + 1

variable {l : ℕ} {p q : Point 2} {x : Site} {s : ℝ}

theorem radius_pos (l : ℕ) (s : ℝ) : 1 ≤ radius l s := Nat.succ_pos _

theorem radius_le (h : 1 ≤ (width l:ℝ)*s) :
    (radius l s : ℝ) ≤ 3*((width l:ℝ)*s) := by
  have h' := Nat.ceil_lt_add_one (zero_le_one.trans h)
  unfold radius
  push_cast
  linarith only [h,h']

theorem round_error (l : ℕ) (p : Point 2) :
    dist ((width l:ℝ) • p) (embed (anchor l p)) ≤ 1/2 := by
  rw [dist_eq_norm]
  exact phase_bound _

theorem norm_anchor (hp : ‖p‖ ≤ 1/4) (l : ℕ) : ‖anchor l p‖ ≤ (width l:ℝ) := by
  have h := dist_triangle (embed (anchor l p)) ((width l:ℝ) • p) 0
  rw [dist_zero_right,dist_zero_right,embed_norm,dist_comm,add_comm,norm_smul,
    Real.norm_of_nonneg (Nat.cast_nonneg _)] at h
  have hh : 1 ≤ (width l:ℝ) := by exact_mod_cast width_pos l
  have he := h.trans (add_le_add (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _))
    (round_error l p))
  linarith only [he,hh]

theorem support (hp : dist (Stair.point l x) p ≤ s) :
    x ∈ move (anchor l p) (box (radius l s)) := by
  have hw : 0 < (width l:ℝ) := Nat.cast_pos.mpr (width_pos _)
  have h := mul_le_mul_of_nonneg_left hp hw.le
  rw [← Real.norm_of_nonneg hw.le,← dist_smul₀,Stair.point,smul_inv_smul₀ hw.ne',
    Real.norm_of_nonneg hw.le] at h
  have he := (dist_triangle _ _ _).trans (add_le_add h (round_error l p))
  rw [dist_eq_norm,← map_sub,embed_norm] at he
  rw [Stress.Fixed.Construction.Mesh.Root.Block.mem_move_box,radius]
  push_cast
  linarith only [he,Nat.le_ceil ((width l:ℝ)*s)]

theorem distance (l : ℕ) (p q : Point 2) :
    (width l:ℝ) * dist p q ≤ dist (anchor l p) (anchor l q) + 1 := by
  have h := dist_triangle ((width l:ℝ) • p) (embed (anchor l p)) ((width l:ℝ) • q)
  have h' := dist_triangle (embed (anchor l p)) (embed (anchor l q)) ((width l:ℝ) • q)
  rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _),
    ← dist_eq_norm] at h
  rw [dist_eq_norm (embed (anchor l p)) (embed (anchor l q)),← map_sub,
    embed_norm,← dist_eq_norm,dist_comm (embed (anchor l q))] at h'
  linarith only [h,h',round_error l p,round_error l q]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Pack
end
