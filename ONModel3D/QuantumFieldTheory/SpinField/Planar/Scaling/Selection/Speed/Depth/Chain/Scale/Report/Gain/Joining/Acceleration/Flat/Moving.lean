module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Flat.Simultaneous
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Flat.Exact

/-! Choose the neighborhood before selecting the insertion kernel. This
allows the Taylor center and the local rows to move with the parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Euclidean

open Filter Network Network.Flow
open scoped Topology Classical ENNReal NNReal
open Network.Eliminate (low)
open Calibration.High (Supply)
open Menu (Column Signal)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u r : ℝ} [FiniteDimensional ℝ (low Q Δ p)] {η θ : Wide}
    (X₀ : Supply κ Q Δ p d u η)
    {M a m n : ℕ} {H δ C P D σ T q : ℝ} {j i b k : ℕ} {A : Type} [Fintype A]
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    (z : Column X₀ s h hw r m j i b k C T)
    (g : Cluster.Scheme X₀.F u r H δ m a)
    (o : Operations X₀.F r H δ η θ C)
    (hp : Cluster.Paid X₀.F η a m H ((X₀.F.ratio.val^(a+n))^(3-d)) q)
    (curve : ℝ → Table.Map X₀.F.Tone)

local notation "L" => low Q Δ p
local notation "B" => X₀.F.ratio.val

set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 850000

theorem moving (w : Lag.Collar X₀.F u r (r*δ/10) a) (hd : BlockDepth X₀ w M m n C P D) :
    ∀ᶠ q in atTop, ∃ hp : Cluster.Paid X₀.F η a m H ((B^(a+n))^(3-d)) q,
      ∀ (K : ℝ) (curve : ℝ → Table.Map X₀.F.Tone),
        curve 0 = X₀.base → AnalyticAt ℝ curve 0 →
      ∃ R > (0:ℝ), ∀ᶠ t in 𝓝 (0:ℝ), ∀ o : Operations X₀.F r H δ η θ C,
        o.bound = K → o.Covariant → ∃ v Y,
        Trajectory X₀ z g o hp curve R (rate (B^(a+n)) D d) t v Y ∧
        Reading X₀ z g o curve (q := q) (n := n) t v Y ∧
        (∀ x, v x = v 0) ∧ (∀ x w, tilt X₀ z v x w = tilt X₀ z v 0 w) ∧
        ∀ l, Y l ∈ Bundle.homogeneous X₀.F u r (q^2) := by
  filter_upwards [Cluster.payment X₀.F η a m H (Real.rpow_pos_of_pos hd.budget.pos (3-d))]
    with q hq
  refine ⟨hq,fun K curve h₀ ha => ?_⟩
  by_cases hx : ∃ o : Operations X₀.F r H δ η θ C, o.bound = K
  · obtain ⟨o,rfl⟩ := hx
    obtain ⟨R,hR,ht⟩ := simultaneous X₀ z g o hq curve w hd h₀ ha
    refine ⟨R,hR,?_⟩
    filter_upwards [ht,common_reading X₀ z g o hq curve hR hd.budget.rate_pos.le
      hd.budget.short h₀ ha] with t h₁ h₂ o' he ho
    obtain ⟨v,Y,hb,hv,hy⟩ := h₁ o' he ho
    refine ⟨v,Y,hb,h₂ o' he v Y hb,fun x => hv x 0,fun x w => ?_,hy⟩
    rw [tilt,tilt,hv x 0]
  exact ⟨1,one_pos,.of_forall fun _ o he => (hx ⟨o,he⟩).elim⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Euclidean
end
