module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Sample

/-! # Integer radii between the two local probes and the outer wall -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Grid (Law)
open Displacement
open Displacement renaming central → derivative
open Shell (mirror)
open Stress.Fixed.Construction.Mesh.Grid
open Stress.Fixed.Construction.Mesh renaming sample → measured

variable {g : ℕ → ℝ} {A C : ℝ} {m : ℕ}

def support (g : ℕ → ℝ) (C A : ℝ) (m : ℕ) : ℕ := 2 * reportRadius g C A m

def factor (b : ℕ) : ℕ := 20 + 2 * b

def reach (b w : ℕ) : ℕ := factor b * w

def ratio (C : ℝ) (b : ℕ) : ℝ := (factor b : ℝ) * (4*C)

theorem support_le (hC : 102 ≤ C) (hM : 1 ≤ depth A (g m)) (hℓ : 8 ≤ length g m) :
    length g m ≤ (support g C A m : ℝ) := by
  have hc : 1 ≤ C := by linarith
  exact (length_le_radius hM (by positivity) hc).trans
    (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)))

theorem reach_le (hC : 102 ≤ C) (hM : 1 ≤ depth A (g m)) (hℓ : 8 ≤ length g m) (b : ℕ) :
    (reach b (support g C A m) : ℝ) ≤ ratio C b * (length g m * depth A (g m)) := by
  have hc : 1 ≤ C := by linarith only [hC]
  have ht : 1 ≤ length g m := by linarith only [hℓ]
  have hu := Nat.ceil_lt_add_one (by positivity : 0 ≤ C * length g m * depth A (g m))
  have hp := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc ht) hM
  rw [reach, support, ratio, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  change 2 * (⌈C * length g m * depth A (g m)⌉₊:ℝ) ≤ _
  linarith only [hu,hp]

theorem ratio_one (hC : 102 ≤ C) (b : ℕ) : 1 ≤ ratio C b := by
  have h : 1 ≤ (factor b : ℝ) := by unfold factor; push_cast; linarith
  exact one_le_mul_of_one_le_of_one_le h (by linarith)

theorem reach_lower (b w : ℕ) : 20*w ≤ reach b w ∧ 2*(b*w) ≤ reach b w := by
  rw [reach,factor,add_mul,mul_assoc]
  exact ⟨Nat.le_add_right _ _,Nat.le_add_left _ _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change
end
