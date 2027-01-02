module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Chart.Reach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Pixel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Represent every node level in physical units, including the extra bottom level for the measured words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Chart

open Finset Filter Critical
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Network.Diagram (radius_triangle radius_distance_comm)
open Chain.Scale.Report.Gain.Joining
open Shield.Lattice (axis axis_dist)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

variable {I : Type} {p : I → Spot} {d : I → ℕ} {m n i₀ : ℕ} {H t : ℝ}

def spacing (m n i₀ : ℕ) : Spacing :=
  ⟨((width n:ℝ)*(width m:ℝ)^i₀)⁻¹,inv_pos.mpr
    (mul_pos (Nat.cast_pos.mpr (width_pos _)) (pow_pos (Nat.cast_pos.mpr (width_pos _)) _))⟩

def factor (s : Spacing) (m : ℕ) := s.val / width m

def scale (s : Spacing) (m j : ℕ) := factor s m * (width m:ℝ)^j

theorem factor_pos (s : Spacing) (m : ℕ) : 0 < factor s m :=
  div_pos s.property (Nat.cast_pos.mpr (width_pos _))

theorem scale_pos (s : Spacing) (m j : ℕ) : 0 < scale s m j :=
  mul_pos (factor_pos ..) (pow_pos (Nat.cast_pos.mpr (width_pos _)) _)

theorem step_size (s : Spacing) (m j : ℕ) :
    scale s m (j+1) = scale s m j * width m := by
  rw [scale,scale,pow_succ,mul_assoc]

theorem node_size (s : Spacing) (m j : ℕ) :
    scale s m (j+1) = s.val * (width m:ℝ)^j := by
  have h : 0 < (width m:ℝ) := Nat.cast_pos.mpr (width_pos _)
  rw [scale,factor,pow_succ]
  field_simp

variable [Fintype I] (C : Chart m n H t p d)

def level (i₀ : ℕ) (i : Position d) : ℕ := i₀ + C.depth i

def apex (i₀ : ℕ) : ℕ := i₀ + C.top + 1

theorem shifted (i₀ j : ℕ) :
    (spacing m n i₀).val * (width m:ℝ)^(i₀+j) = C.a j := by
  induction j with
  | zero =>
    rw [C.first,Nat.add_zero]
    have hw : 0 < (width m:ℝ) := Nat.cast_pos.mpr (width_pos _)
    have hn : 0 < (width n:ℝ) := Nat.cast_pos.mpr (width_pos _)
    change ((width n:ℝ)*(width m:ℝ)^i₀)⁻¹ * _ = _
    field_simp
  | succ j ih => rw [Nat.add_succ,pow_succ,← mul_assoc,ih,C.step]

theorem active_scale (i₀ : ℕ) (i : Position d) :
    scale (spacing m n i₀) m (C.level i₀ i + 1) = C.a (C.depth i) :=
  (node_size ..).trans (C.shifted i₀ (C.depth i))

theorem apex_scale (i₀ : ℕ) :
    scale (spacing m n i₀) m (C.apex i₀) = C.a C.top :=
  (node_size ..).trans (C.shifted i₀ C.top)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Chart
end
