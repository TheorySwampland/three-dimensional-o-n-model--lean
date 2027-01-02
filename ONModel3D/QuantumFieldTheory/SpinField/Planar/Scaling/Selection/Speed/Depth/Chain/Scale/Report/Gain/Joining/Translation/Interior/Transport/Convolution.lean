module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Rebase.Panel.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Power

/-! A measured factor and a remaining test vary along the same arc. Reorder the three finite Taylor indices without interchanging infinite volume limits. -/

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

theorem paired_analytic (g : Band.Germ K U) (A : Table.Map Λ →L[ℝ] Table.Map Ω)
    (hh : AnalyticAt ℝ h 0) :
    AnalyticAt ℝ (fun t => N.eval _ (U t) (A (h t))) 0 :=
  Flow.analytic_apply (((N.eval Ω).analyticAt _).comp g.represented.analyticAt)
    ((A.analyticAt _).comp hh)

theorem paired_coeff (g : Band.Germ K U) (A : Table.Map Λ →L[ℝ] Table.Map Ω)
    (hh : AnalyticAt ℝ h 0) (m : ℕ) :
    Arc.coeff 0 (fun t => N.eval _ (U t) (A (h t))) m =
      ∑ j ∈ range (m+1), N.eval _ (g.z j) (A (Arc.coeff 0 h (m-j))) := by
  have hu : Expands U g.z := g.sum
  have he := (hu.map (N.eval Ω)).apply ((Arc.expands hh).map A)
  refine congrFun ((Arc.expands (paired_analytic g A hh)).unique he ?_) m
  exact Eventually.of_forall fun t => by simp only [Function.comp_apply,zero_add]

theorem triangular_response (m : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    (∑ j ∈ range (m+1), ∑ p ∈ _root_.Finset.HasAntidiagonal.antidiagonal j, f p.1 p.2 (m-j)) =
      ∑ k ∈ range (m+1), ∑ l ∈ range (m-k+1), f k l (m-k-l) := by
  have he := Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Rebase.Panel.triangle
    m (fun k l => f k l (m-k-l))
  refine Eq.trans ?_ he
  refine sum_congr rfl fun j _ => ?_
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range_succ_iff.mp hk
  change f k (j-k) (m-j) = f k (j-k) (m-k-(j-k))
  rw [Nat.sub_sub,Nat.add_sub_of_le hk']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
