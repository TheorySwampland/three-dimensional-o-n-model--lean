module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Height.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Height.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Instance

/-! The finite shell estimate with all other centers fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Height

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian Scaling.Equator.Window
open Ramp (Panel)
open Ramp.Shell (InBand Middle Motion)
open Stress.Fixed.Construction.Mesh.Height.Minimum (volume_cube mem_cube)
open Stress.Fixed.Construction.Mesh.Root.Block
open scoped ENNReal Classical

variable {m n r : ℕ} {L : ℝ} {T : Finset Site}
open Stress.Fixed.Construction.Mesh.Height.Minimum renaming cube → unitCube

variable {ν : Ramp.Channel.State} {d : ℝ≥0∞}

/-- For one fixed center, vary just its shell heights. All other
precisions are fixed terms in the white observation. -/
theorem bound (hc : T.card ≤ m) (ht : Cover.bounded T r)
    (hr : 0 < r) (hL : 1 ≤ L)
    (h : Band.Offered ν n (cap m n) (Band.margin n) L r d)
    (k : Choice T) (p : Heights T n) :
    (∫⁻ u in unitCube (Fin n), score ν r L k (Function.update p k.1 u)) ≤ d := by
  let c := k.1.val
  let P := move c (box r)
  let V := move c (box (2*r))
  let J := Screen.region k.2.val r ∩ V
  let S := Screen.region T (2*r) ∩ V
  let Y (u : Fin n → ℝ) := Screen.clip (panel r L (Function.update p k.1 u)) V
  have hv : V ⊆ move c (box (7*r)) := inside (by omega)
  have hl : L ≤ L ^ 3 := by simpa using pow_le_pow_right₀ hL (show 1 ≤ 3 by decide)
  exact h c PhaseDiagram.XY.aligned 1 (Or.inl rfl) L le_rfl hl P (Screen.wall c r) J S
    (by rw [one_mul])
    (by rw [one_mul]; exact above c r) (local_wall c hr) (inter_subset_right.trans hv)
    (Cover.clipped ht (mem_powerset.mp k.2.property) c) (inter_subset_right.trans hv)
    (@Band.start n) (@Band.stop n) (slope c r L) Y (Band.layout n)
    (by rw [one_mul]; exact motion hc (zero_le_one.trans hL) r p k.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Height
end
