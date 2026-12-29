module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Canonical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Kernel.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Cycle.Transfer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Spectrum.Trace
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Spectrum.Ratio
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! Positive canonical angular transfer matrices and their trace defect. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Matrix

open Scaling.Equator.Loop.Time.Light.Slab
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type*} [Fintype X]

abbrev Layer (X : Type*) (n : ℕ) := X → Angular.Bits n

/-- The normalized transfer uses the canonical left endpoints of the angle cells. -/
def transfer (n : ℕ) (f g : X → X) : Matrix (Layer X n) (Layer X n) ℂ :=
  Kernel.complexTransfer betaChi (Angular.canonical n) f g

theorem transfer_posSemidef (n : ℕ) (f g : X → X) : (transfer n f g).PosSemidef :=
  Kernel.complexTransfer_posSemidef betaChi_pos.le _ _ _

variable [DecidableEq X]

/-- The positive trace at the specified temporal period. -/
def Z (n : ℕ) (L : ℕ+) (f g : X → X) : ℝ :=
  ((transfer n f g) ^ L.val).trace.re

theorem Z_nonneg (n : ℕ) (L : ℕ+) (f g : X → X) : 0 ≤ Z n L f g :=
  Spectrum.trace_pow_nonneg (transfer_posSemidef n f g) L.val

/-- Full bond product of a periodic spin word. -/
def bondWeight (L : ℕ+) (f g : X → X) (u : ZMod L.val → X → Spin 2) : ℝ :=
  ∏ t, ∏ x, Kernel.bond betaChi (u t x) (u t (f x)) *
    Kernel.bond betaChi (u t x) (u t (g x)) * Kernel.bond betaChi (u t x) (u (t+1) x)

omit [DecidableEq X] in
theorem bondWeight_pos (L : ℕ+) (f g : X → X) (u : ZMod L.val → X → Spin 2) :
    0 < bondWeight L f g u := by
  refine Finset.prod_pos fun t _ => Finset.prod_pos fun x _ => ?_
  exact mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (Real.exp_pos _)

theorem trace_eq_average (n : ℕ) (L : ℕ+) (f g : X → X) :
    ((transfer n f g) ^ L.val).trace =
      ↑((Fintype.card (ZMod L.val → Layer X n) : ℝ)⁻¹ *
        ∑ u : ZMod L.val → Layer X n, bondWeight L f g (fun t x => Angular.canonical n (u t x))) := by
  exact Cycle.trace_transfer betaChi (Angular.canonical n) f g

theorem Z_eq_average (n : ℕ) (L : ℕ+) (f g : X → X) :
    Z n L f g = (Fintype.card (ZMod L.val → Layer X n) : ℝ)⁻¹ *
      ∑ u : ZMod L.val → Layer X n, bondWeight L f g (fun t x => Angular.canonical n (u t x)) :=
  (congrArg Complex.re (trace_eq_average n L f g)).trans (Complex.ofReal_re _)

theorem trace_eq_Z (n : ℕ) (L : ℕ+) (f g : X → X) :
    ((transfer n f g) ^ L.val).trace = (Z n L f g : ℂ) := by
  rw [Z_eq_average]
  exact trace_eq_average n L f g

theorem Z_pos (n : ℕ) (L : ℕ+) (f g : X → X) : 0 < Z n L f g := by
  rw [Z_eq_average]
  have hc : 0 < (Fintype.card (ZMod L.val → Layer X n) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  exact mul_pos (inv_pos.mpr hc)
    (Finset.sum_pos (fun _ _ => bondWeight_pos L f g _) Finset.univ_nonempty)

theorem transfer_norm_pos (n : ℕ) (f g : X → X) : 0 < ‖transfer n f g‖ := by
  apply norm_pos_iff.mpr
  intro hz
  have h := Z_pos n 1 f g
  simp only [Z,hz,PNat.val_ofNat,pow_one,Matrix.trace_zero,Complex.zero_re,lt_self_iff_false] at h

/-- Twice the transfer interval bounds the trace defect without a factor
depending on the size of the finite angle or layer space. -/
theorem log_bound (n : ℕ) (L : ℕ+) (f g : X → X) :
    0 ≤ Real.log (Z n L f g / ‖transfer n f g‖ ^ L.val) ∧
      Real.log (Z n L f g / ‖transfer n f g‖ ^ L.val) ≤
        2 * Real.log (Z n L f g) - Real.log (Z n (2*L) f g) := by
  have hZ := Z_pos n L f g
  have hp := pow_pos (transfer_norm_pos n f g) L.val
  have hlow : ‖transfer n f g‖ ^ L.val ≤ Z n L f g :=
    Spectrum.trace_pow_lower (transfer_posSemidef n f g) L.pos
  refine ⟨Real.log_nonneg ((one_le_div hp).mpr hlow),?_⟩
  have hupper : Z n (2*L) f g ≤ Z n L f g * ‖transfer n f g‖ ^ L.val := by
    simp only [Z,PNat.mul_coe,PNat.val_ofNat,two_mul]
    exact Spectrum.trace_pow_add_bound (transfer_posSemidef n f g) L.val L.val
  have h := Real.log_le_log (Z_pos n (2*L) f g) hupper
  rw [Real.log_mul hZ.ne' hp.ne'] at h
  rw [Real.log_div hZ.ne' hp.ne']
  linarith only [h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Matrix
end
