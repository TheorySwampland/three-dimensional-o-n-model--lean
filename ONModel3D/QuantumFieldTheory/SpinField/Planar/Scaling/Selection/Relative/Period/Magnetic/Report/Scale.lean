module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Packing.Nearest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Frame
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose the last admissible power of the ratio at every active
site. A readout with no compression stays at the mesh size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Report

open Network Network.Flow
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Packing (Grid gap nearest nearest_le nearest_le_one grid_lower)

variable {κ : Type} {F : Frame κ} {m : ℕ}

theorem mesh_pos (m : ℕ) : 0 < (width m : ℝ) := Nat.cast_pos.mpr (width_pos _)

def tile (F : Frame κ) (m n : ℕ) : Spacing :=
  ⟨F.ratio.val^n / width m,div_pos (pow_pos F.ratio.property _) (mesh_pos m)⟩

theorem tile_zero : (tile F m 0).val = (width m : ℝ)⁻¹ := by
  change F.ratio.val^0 / (width m:ℝ) = _
  rw [pow_zero,one_div]

structure Grading (F : Frame κ) (m : ℕ) where
  lattice : ∃ p : ℤ, (width m:ℝ) = F.period^p
  base : 1 < F.ratio.val
  fraction : ℝ
  small : fraction ≤ 1
  fine : (width m:ℝ)⁻¹ ≤ fraction

namespace Grading

variable (D : Grading F m) (s : Finset (Grid m)) (i : Grid m)

theorem positive : 0 < D.fraction := (inv_pos.mpr (mesh_pos m)).trans_le D.fine

include D in
theorem tuned (n : ℕ) : ∃ p : ℤ, (tile F m n).val = F.period^p := by
  obtain ⟨p,hp⟩ := D.lattice
  refine ⟨↑(F.long * n) - p,?_⟩
  change (F.period^F.long)^n / (width m:ℝ) = _
  rw [zpow_sub₀ F.period_pos.ne',zpow_natCast,pow_mul,hp]

def target := max 1 (D.fraction * nearest (gap m) s i * width m)

theorem depth_exists : ∃ n : ℕ,
    F.ratio.val^n ≤ D.target s i ∧ D.target s i < F.ratio.val^(n+1) :=
  exists_nat_pow_near (le_max_left _ _) D.base

def depth := (D.depth_exists s i).choose

theorem level : F.ratio.val^(D.depth s i) ≤ D.target s i ∧
    D.target s i < F.ratio.val^(D.depth s i+1) := (D.depth_exists s i).choose_spec

def select (grow : Bool) := if grow then D.depth s i else 0

theorem enlarged {n : ℕ} (hn : n = D.depth s i) (hp : n ≠ 0) :
    (tile F m n).val ≤ D.fraction * nearest (gap m) s i := by
  have hl : 1 < F.ratio.val^n := one_lt_pow₀ D.base hp
  have h : F.ratio.val^n ≤ D.target s i := hn.symm ▸ (D.level s i).1
  exact (div_le_iff₀ (mesh_pos m)).mpr ((le_max_iff.mp h).resolve_left hl.not_ge)

theorem select_le (grow : Bool) :
    (tile F m (D.select s i grow)).val ≤ nearest (gap m) s i := by
  by_cases h : D.select s i grow = 0
  · rw [h,tile_zero]
    exact grid_lower _ _
  have he : D.select s i grow = D.depth s i := by cases grow <;> simp_all [select]
  exact (D.enlarged s i he h).trans (mul_le_of_le_one_left
    ((inv_pos.mpr (mesh_pos m)).le.trans (grid_lower _ _)) D.small)

theorem select_small (grow : Bool) :
    (tile F m (D.select s i grow)).val ≤ D.fraction := by
  by_cases h : D.select s i grow = 0
  · rw [h,tile_zero]
    exact D.fine
  have he : D.select s i grow = D.depth s i := by cases grow <;> simp_all [select]
  exact (D.enlarged s i he h).trans
    (mul_le_of_le_one_right D.positive.le (nearest_le_one _ _ _))

theorem lower : D.fraction / F.ratio.val * nearest (gap m) s i ≤
    (tile F m (D.depth s i)).val := by
  have hb : 0 < F.ratio.val := F.ratio.property
  have h := (le_max_right _ _).trans_lt (D.level s i).2
  rw [pow_succ] at h
  change _ ≤ F.ratio.val^(D.depth s i) / (width m:ℝ)
  rw [div_mul_eq_mul_div,le_div_iff₀ (mesh_pos m),div_mul_eq_mul_div,div_le_iff₀ hb]
  exact h.le

end Grading
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Report
end
