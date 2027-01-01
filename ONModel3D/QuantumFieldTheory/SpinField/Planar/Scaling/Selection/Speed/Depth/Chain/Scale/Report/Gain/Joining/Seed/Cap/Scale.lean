module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Fit.One
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Generate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Cover.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Lines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Generate the row on a punctured open cube. Its outer strip
already suffices for magnetic compression and its closure stays
in the spherical chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap

open Finset MeasureTheory StatisticalMechanics Filter Critical
open Planar.Recovery
open Planar.Recovery.Cell (Row atom)
open scoped Classical Topology ENNReal
local notation "Ω" => SpinConfiguration 2

open NonGaussian QFTInfra.Foundation
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos region)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Recovery.Layer.Band.Tree (combine width_combine)
open Recovery.Block (inflate)
variable {d L m r : ℕ} {x y : Site}

namespace Square

def low : Point 2 := fun _ => -(1/5)
def high : Point 2 := fun _ => 1/5

def shell : Set (Point 2) := Recovery.Block.Placement.inside low high \ {0}

theorem opened : IsOpen shell := by
  apply IsOpen.sdiff _ isClosed_singleton
  exact Recovery.Block.Placement.inside_open.preimage
    (continuous_id.prodMk (continuous_const.prodMk continuous_const))

theorem punctured : 0 ∉ shell := fun h => h.2 rfl

theorem small (z : Point 2) (hz : z ∈ shell) : Critical.Interaction.radius z < 1 := by
  have he : ‖z‖ ≤ 1/5 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/5)).mpr fun i => ?_
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨(hz.1 i).1.le,(hz.1 i).2.le⟩
  exact (Current.Multiple.radius_le_norm z).trans_lt (by linarith only [he])

theorem strip : Recovery.Block.Placement.thin low high (1/10) ⊆ shell := by
  intro z hz
  refine ⟨hz.1,?_⟩
  rintro (h : z = 0)
  obtain ⟨i,hi⟩ := hz.2
  norm_num [h,low,high] at hi

theorem ordered (i : Fin 3) : low i < high i := by norm_num [low,high]

end Square

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end

/-! Fix the cap width to five times the width of the inner
letter box. The integer rectangle then has the exact same physical
corners on every approximating lattice. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap

open Finset MeasureTheory StatisticalMechanics Filter Critical
open Planar.Recovery
open Planar.Recovery.Cell (Row atom)
open scoped Classical Topology ENNReal
local notation "Ω" => SpinConfiguration 2

open NonGaussian QFTInfra.Foundation
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos region)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Recovery.Layer.Band.Tree (combine width_combine)
open Recovery.Block (inflate)
variable {d L m r : ℕ} {x y : Site}

namespace Square

def size (d : ℕ) := combine 2 d
def radius (d L : ℕ) := width d * width L
def corners (d L : ℕ) := inflate (0,0) (radius d L)
def unit (d L : ℕ) := Meet.Restart.mesh (combine (size d) L)

theorem span (d L : ℕ) : width (combine (size d) L) = 5 * radius d L := by
  rw [size,width_combine,width_combine,radius,show width 2 = 5 by decide]
  ring

theorem scale (d L : ℕ) : (unit d L).val * radius d L = 1/5 := by
  change (width (combine (size d) L):ℝ)⁻¹ * radius d L = _
  rw [span,Nat.cast_mul]
  have he : (radius d L:ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.mul_pos (width_pos d)
    (width_pos L)) : (0:ℝ) < radius d L).ne'
  push_cast
  field_simp

theorem left (d L : ℕ) : location (unit d L) (corners d L).1 = low := by
  funext i
  simp only [location,corners,inflate,Pi.zero_apply,zero_sub,Int.cast_neg,Int.cast_natCast,
    mul_neg,scale,low]

theorem right (d L : ℕ) : location (unit d L) (corners d L).2 = high := by
  funext i
  simp only [location,corners,inflate,Pi.zero_apply,zero_add,Int.cast_natCast,scale,high]

theorem rectangle (d L : ℕ) : rect (corners d L) = StatisticalMechanics.move 0 (box (radius d L)) :=
  (Recovery.Block.Cover.cube_rect ..).symm

end Square

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end
