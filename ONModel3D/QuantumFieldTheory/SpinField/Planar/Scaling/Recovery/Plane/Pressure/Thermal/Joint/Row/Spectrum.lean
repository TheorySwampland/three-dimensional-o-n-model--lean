module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Facing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Pillow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Double.Transfer
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Angular
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Spectrum.Trace
import UniqueCFT.Entropy.MatrixOverlap

/-! Each side of the four-hole row has a positive reflected transfer
with the thermal power traces of its own pillow. The common port order
does not affect the reflected operator. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row

open Balance (reflected)
open Balance.Heat.Board.Pillow (surface)
open Pressure.Thermal.Pillow (alternate four gluing)
open Scaling.Equator.Loop.Time.Light.Slab
open _root_.Matrix
open scoped Classical Kronecker Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

variable (d a b c : ℕ+) (n : ℕ)

local notation "W" => alternate d a
local notation "H" => alternate b c
local notation "D" => surface W H four
local notation "E" => surface W H (fourᶜ)
local notation "γ" => pairing W H (A := four) (B := fourᶜ) (fun _ => Finset.mem_compl)

theorem inner_transfer :
    let i := gluing W H four
    let T := reflected ((D).layer n)
    T.PosSemidef ∧ ∀ k : ℕ+, (T^k.val).trace = Thermal.Matrix.Z n k (i.step 0) (i.step 1) :=
  ⟨((D).transfer_data n).1, ((D).transfer_data n).2.2⟩

theorem outer_transfer :
    let i := gluing W H (fourᶜ)
    let T := reflected ((E).layer n ∘ ports n γ)
    T.PosSemidef ∧ ∀ k : ℕ+, (T^k.val).trace = Thermal.Matrix.Z n k (i.step 0) (i.step 1) := by
  have h : reflected ((E).layer n ∘ ports n γ) = reflected ((E).layer n) :=
    (ports n γ).sum_comp (fun p => (E).layer n p ⊗ₖ (E).layer n p)
  dsimp only
  rw [h]
  exact ⟨((E).transfer_data n).1, ((E).transfer_data n).2.2⟩

private theorem trace_complex_pow {I : Type*} [Fintype I] [DecidableEq I]
    (T : Matrix I I ℝ) (k : ℕ) :
    ((T.map Complex.ofReal)^k).trace.re = (T^k).trace := by
  change (((T.map Complex.ofRealHom)^k).trace).re = _
  rw [← Matrix.map_pow, ← AddMonoidHom.map_trace Complex.ofRealHom]
  exact Complex.ofReal_re _

theorem norm_pow_le_trace {I : Type*} [Fintype I] [DecidableEq I] {T : Matrix I I ℝ}
    (hT : T.PosSemidef) {k : ℕ} (hk : 0 < k) : ‖T‖ ^ k ≤ (T^k).trace := by
  simpa only [← Balance.Heat.Board.norm_map_ofReal T, trace_complex_pow T k] using
    Spectrum.trace_pow_lower (UniqueCFT.Entropy.complexLift_posSemidef hT) hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row
end
