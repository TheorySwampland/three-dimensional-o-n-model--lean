module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Partial
import Mathlib.Tactic.Ring

/-! One reflection: real fidelity and the costs of the given expansions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance

open Matrix

open Filter
open scoped Topology MatrixOrder Matrix.Norms.L2Operator Kronecker

variable {I J L : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Fintype L]

theorem one_reflection (X : J → Matrix I I ℝ) (Y : L → Matrix I I ℝ)
    (hp : 0 ≤ reflected X) (hq : 0 ≤ reflected Y)
    (hx : (reflected X).trace = 1) (hy : (reflected Y).trace = 1) :
    fidelity (marginal X) (marginal Y) ^ 4 ≤
      4 * (∑ j, nuclear (X j)) * (∑ k, nuclear (Y k)) *
        fidelity (reflected X) (reflected Y) := by
  let a := envelope X
  let b := envelope Y
  let f := fidelity (reflected X) (reflected Y)
  have he : 4 * (∑ j, nuclear (X j)) * (∑ k, nuclear (Y k)) =
      a.trace * b.trace := by
    unfold a b
    rw [envelope_trace,envelope_trace]
    ring
  rw [he]
  have ht : Continuous (fun P : Matrix I I ℝ => P.trace) := continuous_id.matrix_trace
  have ha := ht.continuousAt.tendsto.comp (perturb_limit a)
  have hb := ht.continuousAt.tendsto.comp (perturb_limit b)
  apply ge_of_tendsto ((ha.mul hb).mul_const f)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0 < s := hs
  have ha' := perturb_pos (envelope_nonneg X) hs'
  have hb' := perturb_pos (envelope_nonneg Y) hs'
  have hx' := (envelope_dominate X hp).trans
    (kron_mono (envelope_nonneg X) (le_perturb a hs') (envelope_nonneg X) (le_perturb a hs'))
  have hy' := (envelope_dominate Y hq).trans
    (kron_mono (envelope_nonneg Y) (le_perturb b hs') (envelope_nonneg Y) (le_perturb b hs'))
  exact (weighted (marginal_nonneg X hp) (marginal_nonneg Y hq) ha' hb').trans
    (mul_le_mul_of_nonneg_left (probe X Y hp hq hx hy ha' hb' hx' hy')
      (mul_nonneg ha'.posSemidef.trace_nonneg hb'.posSemidef.trace_nonneg))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance
end
