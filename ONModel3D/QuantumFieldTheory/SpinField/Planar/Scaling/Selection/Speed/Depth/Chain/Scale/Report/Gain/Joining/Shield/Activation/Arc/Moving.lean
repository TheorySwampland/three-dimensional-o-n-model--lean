module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Response

/-! Recenter a time-dependent change of normal functionals within the insertion. Its coefficients enter by the Cauchy product before the output is read. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc

open Network Network.Flow Finset Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Residue (Expands coeffApply)
open scoped Classical Topology

variable {W U : Type} [MeasurableSpace W] [MeasurableSpace U]
    {f : ℕ → N U} {T : ℝ → Table.Map W} {t p k A B : ℝ}
    {L : ℝ → ℝ} {P : ℝ → N U →L[ℝ] N W}

theorem weighted_sum {x : N U} {z : ℝ} (p : ℝ) (R : Table.Map U)
    (hx : HasSum (fun j => z^j • f j) x) :
    HasSum (fun j => z^j * (p * N.eval _ (f j) R)) (p * N.eval _ x R) := by
  have he : HasSum (fun j => z^j * N.eval _ (f j) R) (N.eval _ x R) := by
    simpa only [map_smul,ContinuousLinearMap.apply_apply,_root_.smul_apply,smul_eq_mul] using!
      (ContinuousLinearMap.apply ℝ ℝ R).hasSum ((N.eval U).hasSum hx)
  exact (he.mul_left p).congr_fun fun j => mul_left_comm _ _ _

theorem moved (hp : AnalyticAt ℝ P t)
    (hf : ∀ᶠ z : ℝ in 𝓝 0, Summable fun j => z^j • f j) :
    Expands (fun z => P (t+z) (∑' j, z^j • f j)) (coeffApply (coeff t P) f) :=
  (expands hp).apply (f := fun z => ∑' j, z^j • f j) (hf.mono fun _ h => h.hasSum)

theorem Answers.moving (hp : AnalyticAt ℝ P t)
    (hf : ∀ᶠ z : ℝ in 𝓝 0, Summable fun j => z^j • f j)
    (h : ∀ᶠ z : ℝ in 𝓝 0, HasSum
      (fun j => z^j * (p * N.eval W (P (t+z) (f j)) (T (t+z)))) (k * L (t+z))) :
    Answers (coeffApply (coeff t P) f) T p k t L := by
  filter_upwards [hf,moved hp hf,h] with z h₁ h₂ h₃
  have hs : HasSum (fun j => z^j • P (t+z) (f j)) (P (t+z) (∑' j, z^j • f j)) := by
    simpa only [map_smul] using! (P (t+z)).hasSum h₁.hasSum
  have he := (weighted_sum p (T (t+z)) hs).unique h₃
  rw [← he]
  exact weighted_sum p _ h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc
end
