module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Transport.Convolution

/-! Differentiate the moving passive letter and retain the whole physical response. This coefficient identity only uses the actual issue on a fixed unvisited position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice

open Network Network.Flow Filter Finset
open Scaling.Selection.Letter.Period.Magnetic (N)
open Shield.Frontier.Letter.Activation.Record
open Residue (Expands coeffApply)
open scoped Classical Topology

variable {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {K L : ℝ} {U : ℝ → N Ω} {h : ℝ → Table.Map Λ}

set_option maxHeartbeats 800000

theorem issued_series (g : Band.Motion K L U)
    (J : ℕ → N Λ) (c : ℝ) (C : Table.Map Λ →L[ℝ] Table.Map Ω)
    (A : ℕ → Table.Map Λ →L[ℝ] Table.Map Ω)
    (hJ : ∀ j f, c * N.eval _ (J j) f = N.eval _ (g.slope.z j) (C f) +
      ∑ p ∈ _root_.Finset.HasAntidiagonal.antidiagonal j, N.eval _ (g.original.z p.2) (A p.1 f))
    (hh : AnalyticAt ℝ h 0) (m : ℕ) :
    c * (∑ j ∈ range (m+1), N.eval _ (J j) (Arc.coeff 0 h (m-j))) =
      Arc.coeff 0 (fun t => N.eval _ (deriv U t) (C (h t))) m +
      ∑ k ∈ range (m+1), Arc.coeff 0 (fun t => N.eval _ (U t) (A k (h t))) (m-k) := by
  rw [mul_sum,paired_coeff g.slope C hh]
  simp only [hJ,sum_add_distrib]
  refine congrArg (_ + ·) ?_
  refine (triangular_response m
    (fun k l n => N.eval _ (g.original.z l) (A k (Arc.coeff 0 h n)))).trans ?_
  exact sum_congr rfl fun k _ => (paired_coeff g.original (A k) hh (m-k)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
