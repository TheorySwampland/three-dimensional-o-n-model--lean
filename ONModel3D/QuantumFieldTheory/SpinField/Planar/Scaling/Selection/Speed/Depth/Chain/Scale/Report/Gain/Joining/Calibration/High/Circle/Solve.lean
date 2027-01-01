module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Invert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Emit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Gather
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Vary

/-! Solving the real Gram equation near the center and then taking
the jet gives the dual of the printed chain on exactly that input. -/


@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle

open Critical Network Network.Flow Network.Flow.Slot Filter
open scoped Topology Ring

open Letter.Period.Magnetic Letter.Period.Magnetic.Recovery
open Letter.Period.Magnetic.Recovery.Local.Link (Sheet trace)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open scoped Classical

open Network.Eliminate (low)
open Network.Flow.Joint.Change (exterior exterior_analytic)

variable {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {η : Wide} (X : Supply κ Q Δ p d u η)


variable {ι : Type} [Fintype ι] [DecidableEq ι] {n M : ℕ}
    {f : ι → MvPowerSeries ι ℝ}
    {hn : n ≤ M} {ψ : QuotientRing ι f M →ₐ[ℝ] RealJet n}
    {x : (ι → ℝ) → Table.Map X.F.Tone}
    (S : Sheet hn ψ X.h X.o x)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 220000

local notation "E" => Mass X.F u
local notation "V" => (κ → ℝ)
local notation "J" => Jet ℂ n

theorem feedback_state (hx : x 0 = X.base)
    {a : (ι → ℝ) → Mass X.F u} {p₀ : Mark.Space (Jet ℂ n)} (ha : Track S a p₀) :
    Track S (fun z => X.c.column η ((X.gram (x z))⁻¹ʳ (exterior X.F X.h X.o (x z) (a z))))
      (S.chain.F (S.chain.D (S.chain.G p₀))) := by
  let v := fun z => exterior X.F X.h X.o (x z) (a z)
  have hG := X.gram_analytic.comp_of_eq S.analytic hx
  have hu : IsUnit ((X.gram ∘ x) 0) := by
    rw [Function.comp_apply,hx,X.gram_base]
    exact X.m.control.unit
  have hv : AnalyticAt ℝ v 0 :=
    analytic_apply ((exterior_analytic X.F X.h X.o _).comp S.analytic) ha.analytic
  have hc := analytic_apply (operator_inverse hG hu) hv
  have he := sampled_solve (trace hn ψ) S.chain hG hc (traced_gram X S hx) (y := v)
  have h₁ : ∀ᶠ z in 𝓝 0, (X.gram ∘ x) z (((X.gram ∘ x) z)⁻¹ʳ (v z)) = v z := by
    filter_upwards [hG.continuousAt.tendsto.eventually (Units.isOpen.mem_nhds hu)] with z hz
    exact congrArg (fun L : V →L[ℝ] V => L (v z)) (Ring.mul_inverse_cancel _ hz)
  have hr := Track.emit S X.c hc
  rw [he h₁,show sampled (trace hn ψ) v = _ from ha.gather] at hr
  exact hr


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
