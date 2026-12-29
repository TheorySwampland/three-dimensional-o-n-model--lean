module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Flat.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Cycle.Transfer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Spectrum.Trace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Power means and pressure monotonicity on rectangular tori -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Flat

open StatisticalMechanics PhaseDiagram
open Cylinder.High (Torus)
open Filter
open scoped ComplexOrder Topology Matrix.Norms.L2Operator


variable (β : ℝ) (n : ℕ) (L b d : ℕ+)

theorem trace_eq_finite : Matrix.trace (transfer β n b d ^ L.val) = finite β n L b d := by
  let e := Equiv.curry (ZMod L.val) (Section b d) (Angular.Bits n)
  rw [transfer, Kernel.complexTransfer, Cycle.trace_transfer, finite, partition_eq,
    Fintype.card_congr e]
  apply congrArg Complex.ofReal
  congr 1
  symm
  exact Fintype.sum_equiv e _ _ fun u => bonds β L b d (Angular.field n u)

variable {β : ℝ} {L N : ℕ+}

theorem finite_power_le (hβ : 0 ≤ β) (hLN : L ≤ N) :
    finite β n N b d ^ L.val ≤ finite β n L b d ^ N.val := by
  have h := Spectrum.trace_power_le (transfer_pos n b d hβ) L.pos
    (show L.val ≤ N.val from hLN)
  rwa [trace_eq_finite β n N b d, trace_eq_finite β n L b d,
    Complex.ofReal_re, Complex.ofReal_re] at h

theorem full_power_le (hβ : 0 ≤ β) (hLN : L ≤ N) :
    full β N b d ^ L.val ≤ full β L b d ^ N.val :=
  le_of_tendsto_of_tendsto
    ((finite_tendsto β N b d).pow L.val) ((finite_tendsto β L b d).pow N.val)
    (Eventually.of_forall fun n => finite_power_le n b d hβ hLN)

def density (β : ℝ) (L b d : ℕ+) : ℝ :=
  Real.log (full β L b d) / (L.val * (b.val:ℝ) * d.val)

theorem density_rotate (β : ℝ) (L b d : ℕ+) : density β L b d = density β d L b := by
  rw [density,density,full_rotate β L b d]
  congr 1
  ring

theorem density_le (hβ : 0 ≤ β) (hLN : L ≤ N) :
    density β N b d ≤ density β L b d := by
  have h := Real.log_le_log (pow_pos (full_pos β N b d) _) (full_power_le b d hβ hLN)
  rw [Real.log_pow, Real.log_pow] at h
  have hb := b.pos
  have hd := d.pos
  have hL := L.pos
  have hN := N.pos
  rw [density,density,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = (L.val * Real.log (full β N b d)) * ((b.val:ℝ)*d.val) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (b.val:ℝ)*d.val)).trans_eq (by ring)

theorem density_mono {b d b' d' : ℕ+} (hβ : 0 ≤ β) (hL : L ≤ N)
    (hb : b ≤ b') (hd : d ≤ d') : density β N b' d' ≤ density β L b d := by
  refine (density_le b' d' hβ hL).trans ?_
  rw [density_rotate β L b' d',density_rotate β L b d]
  refine (density_le L b' hβ hd).trans ?_
  rw [density_rotate β d L b',density_rotate β d L b]
  exact density_le d L hβ hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Flat
end
