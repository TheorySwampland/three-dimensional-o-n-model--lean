module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Iteration

/-! Remove the scalar accumulated by the long period, while
retaining the prices of the original marks of the input. -/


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

theorem arc_state (hx : x 0 = X.base) (hr : S.rate = X.m.a)
    (w : Slot.Local X.F u) (k : ℕ) :
    Track S (fun z => X.arc k (x z) (point η w)) ((S.chain.T^k) (S.active w)) := by
  let c := X.m.a * X.F.ratio.val^3
  have hc : 0 < c := mul_pos X.m.positive X.h.radius
  have hb := iterate_state X S hx hr w k
  dsimp only at hb
  have hv := hb.const ((c⁻¹)^k)
  rw [Mark.Chain.weighted_power,← map_pow,IsScalarTower.algebraMap_smul J] at hv
  have he : (c⁻¹)^k * (X.m.a * X.F.ratio.val^3)^k = 1 := by
    change (c⁻¹)^k * c^k = 1
    rw [← mul_pow,inv_mul_cancel₀ hc.ne',one_pow]
  rw [smul_smul,he,one_smul] at hv
  exact hv


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
