module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Shell.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Shell.Reduce
import Mathlib.Tactic.Linarith

/-! A centre used by a wall has room for its local construction.
The two enlarged cells still lie on opposite sides of a large gap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Shell

open Filter MeasureTheory Finset StatisticalMechanics
open Equator.Prior.Sheet (Covered Graph cube_mono window)
open Equator.Window.Bridge (in_cube)
open Equator.Window.Ramp (neighbor_ball)
open UniqueCFT.Entropy (cmi cmi_symm cmi_chain Submodular)
open Stress.Fixed.Construction.Displacement.Report

variable {R r n t k l : ℕ} {o c d : Site} {A B J P T U V : Finset Site}

variable {β : ℝ} {q : ℕ}

theorem room (s : Scale β R n r q) (hc : c ∈ move o (box (3*R))) :
    move c (box (20*r)) ⊆ move o (box (4*R)) := by
  intro x hx
  have h₁ := in_cube.mp hx
  have h₂ := in_cube.mp hc
  have h₃ : 100*(r:ℝ) ≤ R := by exact_mod_cast s.small
  apply in_cube.mpr
  push_cast at h₁ h₂ ⊢
  linarith only [h₁,h₂,h₃,dist_triangle x c o,Nat.cast_nonneg (α := ℝ) r]

theorem spread (s : Scale β R n r q)
    (hca : (piece (edge o (R-1)) r c).Nonempty) (hdb : (piece (edge o (2*R)) r d).Nonempty) :
    ∀ x ∈ move c (box (2*r)), ∀ y ∈ move d (box (2*r)), ((r+n:ℕ):ℝ) < dist x y := by
  obtain ⟨a,ha⟩ := hca
  obtain ⟨b,hb⟩ := hdb
  obtain ⟨ha,ha'⟩ := mem_inter.mp ha
  obtain ⟨hb,hb'⟩ := mem_inter.mp hb
  have hR : 1 ≤ R := le_trans (by decide) s.large
  have h₁ := (mem_sdiff.mp ha).1
  rw [Nat.sub_add_cancel hR] at h₁
  have h₂ : ((2*R:ℕ):ℝ) < dist b o := lt_of_not_ge fun h => (mem_sdiff.mp hb).2 (in_cube.mpr h)
  intro x hx y hy
  have ho := in_cube.mp h₁
  have hc := in_cube.mp ha'
  have hd := in_cube.mp hb'
  have h₃ := in_cube.mp hx
  have h₄ := in_cube.mp hy
  have h₅ : 100*(r:ℝ) ≤ R := by exact_mod_cast s.small
  have h₆ : 4*(n:ℝ) ≤ R := by exact_mod_cast s.upper
  push_cast at h₂ h₃ h₄ ⊢
  rw [dist_comm b o] at h₂
  rw [dist_comm a o] at ho
  rw [dist_comm x c] at h₃
  rw [dist_comm b d] at hd
  linarith only [h₂,ho,hc,hd,h₃,h₄,h₅,h₆,Nat.cast_nonneg (α := ℝ) r,
    dist_triangle o a b,dist_triangle a c b,dist_triangle c x b,dist_triangle x y b,
    dist_triangle y d b]

theorem cancel {u C a b : ℝ} (hu : 0 ≤ u) (hc : 0 ≤ C) (hb : 0 ≤ b)
    (h₁ : a ≤ (2000 * (1+u))^3) (h₂ : b ≤ (2000 * (1+u))^3) :
    a * (b * (C / (1+u)^6)) ≤ 2000^6 * C := by
  refine (mul_le_mul h₁ (mul_le_mul_of_nonneg_right h₂ (by positivity))
    (by positivity) (by positivity)).trans_eq ?_
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Shell
end
