module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Quiet.Scalar

/-! Extract the Taylor coefficients of a priced response to a moving test. The expansion itself proves analyticity of the response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Response

open Network Network.Flow Finset Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Residue (Expands)
open scoped Classical Topology

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ a : Wide} {B p c : ℝ} {X : Finset Site} {D : Record F W η θ B X}
    {T : Wide → ℝ → Table.Map W} {L : ℝ → ℝ}

theorem expansion (ha : η.val ≤ a.val) (hb : a.val ≤ θ.val)
    (hT : AnalyticAt ℝ (T a) 0) (w : W)
    (h : Arc.Answers (fun j => D.run a j w) (T a) p c 0 L) :
    Expands (fun t => c * L t) (fun m => p *
      ∑ i ∈ range (m+1), N.eval _ (D.run a i w) (Arc.coeff 0 (T a) (m-i))) := by
  have he := Arc.moving (D := D) (T := T) ha hb hT w
  filter_upwards [he,h,Arc.kernel_value (D := D) ha hb w] with t ht hv hk
  rw [zero_add] at ht hv
  have hx : p * N.eval _ (Arc.kernel D a w t) (T a t) = c * L t :=
    ((hk (T a t)).mul_left p).unique (hv.congr_fun fun i => mul_left_comm ..)
  rw [← hx]
  exact (ht.mul_left p).congr_fun fun i => mul_left_comm ..

theorem analytic_and_coeff {s : ℕ → ℝ} (hc : c ≠ 0)
    (h : Expands (fun t => c * L t) s) :
    AnalyticAt ℝ L 0 ∧ ∀ n, s n = c * Arc.coeff 0 L n := by
  have he : Expands L (fun n => c⁻¹ * s n) := by
    filter_upwards [h] with t ht
    have hh := ht.mul_left c⁻¹
    rw [inv_mul_cancel_left₀ hc] at hh
    exact hh.congr_fun fun i => mul_left_comm ..
  have ha := Route.Trace.scalar_analytic he
  refine ⟨ha,fun n => ?_⟩
  have hv : Expands L (Arc.coeff 0 L) := by
    simpa only [zero_add] using Arc.expands ha
  have h₁ := congrFun (he.unique hv Filter.EventuallyEq.rfl) n
  rw [← h₁,mul_inv_cancel_left₀ hc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Response
end
