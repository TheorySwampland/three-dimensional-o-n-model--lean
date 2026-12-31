module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Rank
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Measure all cells in units of the requested top layer. Integer
pixel centers map exactly to the real task centers. Adjacent sizes
are separated by the odd block ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset StatisticalMechanics
open Experiment (Layout)
open Layer (Issue)
open Layer.Issue (source)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

variable {m n ℓ N R : ℕ} {L : Layout m}
    {i j : L.Index} {a b : ℕ}

def stride (m ℓ i : ℕ) := width (Layout.radius m ℓ i)

theorem stride_pos (m ℓ i : ℕ) : 0 < stride m ℓ i := width_pos _

def tick (m ℓ N : ℕ) := (stride m ℓ N:ℝ)⁻¹

theorem tick_pos (m ℓ N : ℕ) : 0 < tick m ℓ N :=
  inv_pos.mpr (Nat.cast_pos.mpr (stride_pos _ _ _))

def size (m ℓ N i : ℕ) := tick m ℓ N * stride m ℓ i

theorem size_pos (m ℓ N i : ℕ) : 0 < size m ℓ N i :=
  mul_pos (tick_pos ..) (Nat.cast_pos.mpr (stride_pos ..))

theorem size_self (m ℓ N : ℕ) : size m ℓ N N = 1 :=
  inv_mul_cancel₀ (Nat.cast_pos.mpr (stride_pos ..)).ne'

theorem size_later (m ℓ N i d : ℕ) :
    size m ℓ N (i+d) = size m ℓ N i * (width m:ℝ)^d := by
  simp only [size,stride,Layout.radius_width,pow_add,Nat.cast_mul,Nat.cast_pow,mul_assoc]

theorem size_ratio (hm : 0 < m) (h : a < b) :
    3*size m ℓ N a ≤ size m ℓ N b := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [Nat.add_assoc,size_later,mul_comm]
  have hg : 3 ≤ (width m:ℝ) := by
    exact_mod_cast (show 3 ≤ width m by unfold width; omega)
  exact mul_le_mul_of_nonneg_left
    (hg.trans (le_self_pow₀ (by linarith only [hg]) (by omega))) (size_pos ..).le

theorem size_strict (hm : 0 < m) : StrictMono (size m ℓ N) := by
  intro a b h
  linarith only [size_pos m ℓ N a,size_ratio (ℓ := ℓ) (N := N) hm h]

def point (L : Layout m) (ℓ N : ℕ) (i : L.Index) :=
  axis (size m ℓ N (L.level i)) (L.slot i)

theorem point_eq (L : Layout m) (ℓ N : ℕ) (i : L.Index) :
    axis (tick m ℓ N) (L.position ℓ i) = point L ℓ N i := by
  simp only [Layout.position,Stress.Fixed.Construction.Mesh.Root.Block.center,zero_add,axis_mul]
  rfl

theorem same_dist (he : L.level i = L.level j) :
    dist (point L ℓ N i) (point L ℓ N j) = size m ℓ N (L.level i) * dist (L.slot i) (L.slot j) := by
  unfold point
  rw [← he,axis_dist (size_pos ..)]

theorem same_pos (he : L.level i = L.level j) (hn : i ≠ j) :
    size m ℓ N (L.level i) ≤ dist (point L ℓ N i) (point L ℓ N j) := by
  rw [same_dist he]
  exact le_mul_of_one_le_right (size_pos ..).le (lattice_gap (fun h => hn (L.slot_unique he h)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
