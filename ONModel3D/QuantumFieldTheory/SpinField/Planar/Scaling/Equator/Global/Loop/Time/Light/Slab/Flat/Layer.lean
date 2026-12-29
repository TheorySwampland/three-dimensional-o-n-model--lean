module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Flat.Pressure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Canonical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Torus.Angular.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Cycle.Transfer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Spectrum.Trace
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Spectrum.Ratio

/-! # Canonical finite-angle transfer matrices at the critical temperature -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Flat

open StatisticalMechanics PhaseDiagram
open Cylinder.High (Torus)
open Filter
open scoped ComplexOrder Topology Matrix.Norms.L2Operator


open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)

abbrev Layer (n : ℕ) (b d : ℕ+) := Section b d → Angular.Bits n

/-- The canonical spin truncation respects exact replacement of any
finite set of recorded bits. -/
def layer (n : ℕ) (b d : ℕ+) : Matrix (Layer n b d) (Layer n b d) ℂ :=
  Kernel.complexTransfer betaChi (Angular.canonical n) (· + (1,0)) (· + (0,1))

def Z (n : ℕ) (L b d : ℕ+) : ℝ :=
  Slab.Torus.partitionWith Angular.canonical betaChi (Cylinder.High.box L b d) n

variable (n : ℕ) (L b d : ℕ+)

theorem layer_pos : (layer n b d).PosSemidef :=
  Kernel.complexTransfer_posSemidef betaChi_pos.le _ _ _

theorem Z_pos : 0 < Z n L b d := Slab.Torus.partitionWith_pos _ _ _ _

theorem Z_tendsto : Tendsto (fun n => Z n L b d) atTop (𝓝 (full betaChi L b d)) :=
  Slab.Torus.partitionWith_tendsto _ _ _ Angular.canonical_tendsto

theorem trace_layer : Matrix.trace (layer n b d ^ L.val) = Z n L b d := by
  let e := Equiv.curry (ZMod L.val) (Section b d) (Angular.Bits n)
  rw [layer,Kernel.complexTransfer,Cycle.trace_transfer,Z,Slab.Torus.partitionWith,
    Fintype.card_congr e]
  apply congrArg Complex.ofReal
  congr 1
  symm
  exact Fintype.sum_equiv e _ _ fun u => bonds betaChi L b d (Angular.canonical n ∘ u)

theorem trace_re : (layer n b d ^ L.val).trace.re = Z n L b d := by
  rw [trace_layer,Complex.ofReal_re]

theorem layer_pow_le : ‖layer n b d‖ ^ L.val ≤ Z n L b d := by
  rw [← trace_re]
  exact Spectrum.trace_pow_lower (layer_pos n b d) L.pos

theorem layer_norm_pos : 0 < ‖layer n b d‖ := by
  apply norm_pos_iff.mpr
  intro hz
  have h := trace_re n 1 b d
  rw [hz,zero_pow (show (1:ℕ+).val ≠ 0 by decide),Matrix.trace_zero,Complex.zero_re] at h
  exact (Z_pos n 1 b d).ne h

theorem Z_ratio (k : ℕ) :
    Z n ⟨L.val+k, Nat.add_pos_left L.pos k⟩ b d ≤ Z n L b d * ‖layer n b d‖^k := by
  let R : ℕ+ := ⟨L.val+k, Nat.add_pos_left L.pos k⟩
  change Z n R b d ≤ _
  rw [← trace_re,← trace_re]
  exact Spectrum.trace_pow_add_bound (layer_pos n b d) _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Flat
end
