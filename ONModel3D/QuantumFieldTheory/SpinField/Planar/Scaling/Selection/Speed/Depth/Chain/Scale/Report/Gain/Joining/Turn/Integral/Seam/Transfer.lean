module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Vacant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Sphere.Halo

/-! Transport both cutoffs of a shell. The two domains may use different template indices and the initial diagram can be empty. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam

open Network Network.Flow MeasureTheory
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open QFTInfra.Foundation (Point)
open Joint.Density (ChargedAt)
open Shield.Frontier.Letter.Activation.Route.Trace.Component.Intrinsic (populated)
open scoped Classical

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {W : Flow.Family → ℝ}
    {o : F.Tables} {P : Type} [MeasurableSpace P] {d : ℕ}
    (E : F.Quantity o (Frame.Place d)) (he : E.weight = F.placed d)
    (σ : P → Flow.Family) (hσ : Measurable σ)
    (Z : Set (P × Point 2)) (hZ : MeasurableSet Z)
    (τ : P → Flow.Family) (hτ : Measurable τ)
    (σ' : P → Flow.Family) (hσ' : Measurable σ')
    (Z' : Set (P × Point 2)) (hZ' : MeasurableSet Z')
    (τ' : P → Flow.Family) (hτ' : Measurable τ')
    {a b : P}

set_option maxHeartbeats 1200000 in
theorem transfer (j : Fin d) (R : Rigid)
    (hn : (nodes (σ a)).image R.item = nodes (σ' b))
    (hr : Room.Region F T F.bound (σ a) (τ a) {y | (a,y) ∈ Z} 1)
    (hr' : Room.Region F T F.bound (σ' b) (τ' b) {y | (b,y) ∈ Z'} 1)
    (hz : ∀ y, (a,y) ∈ Z ↔ (b,R.point y) ∈ Z')
    (hy : ∀ y, (a,y) ∈ Z → Room.Avoids F T (σ a) y)
    (hempty : (σ a).1 = 0 → (σ' b).1 = 0 → SamePrice F (τ a) (τ' b))
    (hd : Sphere.Respects T E W) :
    (Sphere.read E he σ hσ Z hZ τ hτ T.fine).form W (a,j) =
      polarity R.turn.2 (σ a) * (Sphere.read E he σ' hσ' Z' hZ' τ' hτ' T.fine).form W (b,j) := by
  rw [Sphere.expression,Sphere.expression,if_congr (fair R hn hz F T.fine j) rfl rfl]
  split
  · refine R.measured _ _ _ fun y => ?_
    rw [grain R hn hz F T.fine j]
    by_cases hy' : (a,y) ∈ Z
    · have hc : ChargedAt F T.fine σ (F.diagram.pull τ hτ) a y ↔
          ChargedAt F T.fine σ' (F.diagram.pull τ' hτ') b (R.point y) := by
        by_cases hw : (σ a).1 = 0
        · have hv : (σ' b).1 = 0 := by
            by_contra hv
            exact populated ((R.node_image _).trans hn).symm hv hw
          exact empty_charge hw hv (hempty hw hv) _
        have hv := populated ((R.node_image _).trans hn) hw
        exact iff_of_true (hr.price hw y hy') (hr'.price hv _ ((hz _).mp hy'))
      rw [if_congr hc (hd R hr.proper hr'.proper hn y (hy y hy') j) rfl]
      split
      · exact mul_left_comm _ _ _
      simp only [mul_zero]
    simp only [Frame.grain,Set.indicator_of_notMem (mt (hz y).mpr hy'),zero_mul,mul_zero]
  rw [mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam
end
