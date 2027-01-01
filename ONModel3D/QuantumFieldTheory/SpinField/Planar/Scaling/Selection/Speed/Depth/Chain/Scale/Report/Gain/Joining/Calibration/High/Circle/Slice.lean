module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Neighborhood
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Roots

/-! An exact operator identity on the whole real jet space. The
remainder and both changes of coordinates are independent of the input. -/


@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle

open Critical Network Network.Flow Network.Flow.Slot Filter
open scoped Topology Ring

open Letter.Period.Magnetic Letter.Period.Magnetic.Recovery
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)

open Network.Eliminate (low)
open Network.Flow.Joint.Change (exterior exterior_analytic)

variable {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {η : Wide} (X : Supply κ Q Δ p d u η)


variable {ι : Type} [Fintype ι] [DecidableEq ι] {n M : ℕ}
    {f : ι → MvPowerSeries ι ℝ} (hn : n ≤ M) (ψ : QuotientRing ι f M →ₐ[ℝ] RealJet n)
    {x : (ι → ℝ) → Table.Map X.F.Tone}

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 220000

local notation "E" => Mass X.F u

theorem split_jet (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = X.base) (j : ℕ) (v : Values n E) :
    Recovery.apply (expand hn ψ (X.arc j ∘ x)) v - remainder X hn ψ x j v =
      Recovery.apply (expand hn ψ (exit X ∘ x)) ((Recovery.apply (expand hn ψ (step X ∘ x))^j)
        (Recovery.apply (expand hn ψ (entry X ∘ x)) v)) := by
  let T := extract («E» := E) (G := E) (X.F.ratio.val^d) j
  have hb := (boundary_analytic X).comp_of_eq hx h₀
  have ht := (T.analyticAt _).comp hb
  have ha := (X.arc_analytic j).comp_of_eq hx h₀
  have hv := (visible_analytic X j).comp_of_eq hx h₀
  have he : X.arc j ∘ x =ᶠ[𝓝 0]
      fun z => (T ∘ (boundary X ∘ x)) z + (visible X j ∘ x) z := by
    have h := hx.continuousAt.tendsto
    rw [h₀] at h
    filter_upwards [h.eventually (split_near X)] with z hz
    exact hz j
  rw [apply_near_sum hn ψ ha ht hv he,_root_.add_apply]
  change remainder X hn ψ x j v + _ - remainder X hn ψ x j v = _
  rw [add_sub_cancel_left]
  exact apply_orbit hn ψ ((exit_analytic X).comp_of_eq hx h₀)
    ((step_analytic X).comp_of_eq hx h₀) ((entry_analytic X).comp_of_eq hx h₀) j v


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
