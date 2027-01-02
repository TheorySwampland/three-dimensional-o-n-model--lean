module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Axis
import Mathlib.Tactic.Linarith

/-! One grid for each true annulus. The grid depth is relative to the common fine mesh and does not include any bottom part of a restart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Finset Filter
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Chain.Scale.Report.Gain.Joining.Shield.Lattice (axis)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Network.Volume (diameter size_le)
open scoped Classical Topology

variable {I : Type} {p : I → Spot} {d : I → ℕ} {m n : ℕ} {H t : ℝ}

def reach (p : I → Spot) (d : I → ℕ) (t : ℝ) (i : Position d) :=
  (p i.1).size t (i.2.val+1)

def diameterAt [Fintype I] (p : I → Spot) :=
  diameter (fun i => (p i).y) (fun i => (p i).R)

structure Chart (m n : ℕ) (H t : ℝ) {I : Type} [Fintype I] (p : I → Spot) (d : I → ℕ) where
  a : ℕ → ℝ
  positive : ∀ j, 0 < a j
  first : a 0 = (width n:ℝ)⁻¹
  step : ∀ j, a (j+1) = a j * width m
  top : ℕ
  low : 64*diameterAt p ≤ a top
  high : a top ≤ 64*(width m:ℝ)*diameterAt p
  depth : Position d → ℕ
  z : Position d → Site
  u : Position d → ℕ
  lower : ∀ i, H * a (depth i) ≤ reach p d t i
  upper : ∀ i, reach p d t i ≤ H * width m * a (depth i)
  round : ∀ i, u i = ⌈reach p d t i / a (depth i)⌉₊
  near : ∀ i, dist (axis (a (depth i)) (z i)) (p i.1).x ≤ a (depth i)

theorem reach_pos (p : I → Spot) (ht : 4 ≤ t) (i : Position d) :
    0 < reach p d t i := (p i.1).size_pos ht _

variable [Fintype I]

theorem diameter_pos [Nonempty I] (p : I → Spot) : 0 < diameterAt p := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact (p i).start.trans_le (size_le (fun j => (p j).y) (fun j => (p j).R) i)

omit [Fintype I] in
theorem reach_le (p : I → Spot) (ht : 4 ≤ t) (i : Position d) :
    t * reach p d t i ≤ (p i.1).R := by
  rw [reach,← (p i.1).next ht]
  exact div_le_self (p i.1).start.le (one_le_pow₀ (by linarith : 1 ≤ t))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
