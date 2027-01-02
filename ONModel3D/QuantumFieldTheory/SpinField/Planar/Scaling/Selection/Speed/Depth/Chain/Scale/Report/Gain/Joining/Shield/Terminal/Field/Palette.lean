module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.Field.Capture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Release.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Stationary.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.Field.Action

/-! Project the full analytic family using the original tag action. Every iterate has the calibrated color and uses the same observed dimension. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit

open Filter Finset Network Network.Flow
open Slot (Mass Room)
open Network.Eliminate (low)
open Calibration.High (Supply)
open Calibration.High.Interpret (Stamp)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Report (Step vacuum)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Letter.Period.Magnetic.Recovery
open Critical.Interaction (Kernel UnitTwoPoint)
open scoped Topology Classical

variable {κ A Θ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype A] [Fintype Θ] {Q : FieldLaw 2} {Δ p d u σ : ℝ}
    [FiniteDimensional ℝ (low Q Δ p)] {θ : Wide}
    (X : Supply κ Q Δ p d u θ)
    {m k : ℕ} (S : Step X.F u Δ σ m (A × Tag.Bits) Θ)
    (ρ : Group3 →* Equiv.Perm A)
    {Y : ℝ → A × Tag.Bits → Mass X.F u}
    {U : Table.Map X.F.Tone → A × Tag.Bits → Mass X.F u}

local notation "P" => Initial.Orbit.project (F := X.F) (u := u) (bits ρ)

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

theorem palette (sp : Spectrum Q Δ) (g : Supply.Gap σ Q Δ d)
    (hd : 3 ≤ d) (hg : Δ+2*σ ≤ 3)
    (ho : S.op = X.replacement g sp k) (hm : S.mark = Tag.mark)
    (hY : AnalyticAt ℝ Y Δ)
    (hA : Calibration.Stationary.Attracts S P (P (Y Δ)) U) :
    ∀ᶠ v in 𝓝 X.base, ∀ t : Stamp X.h X.m.a X.o v, X.Magnetic σ k v t →
      ∀ {K : Kernel 2} {z : ℝ}, Mark.Agrees t.L K z →
      Mobius.Table.Symmetric K → UnitTwoPoint K z →
      |z-Δ| ≤ σ ∧ Tendsto (fun n => (S.action P v)^[n] (P (Y z))) atTop (𝓝 (U v)) ∧
      ∀ Z, Full.Step.normalized (bits ρ) θ Z →
        Calibration.Gap.Release.Colors X.h (X.F.put X.o θ.width v) S v Z := by
  have hb : S.op.base = X.base := by rw [ho]; rfl
  have hf := Calibration.Gap.Release.colors_along (A := A × Tag.Bits) (Θ := Θ)
    (n := m) (k := k) X hd g hg sp
  filter_upwards [capture_stamp X S P g.positive hb hY hA,hf]
    with v hv hf' t ht K z ha hs hu
  have he := hv t ha hs hu
  refine ⟨he.1,he.2,fun Z hZ => hf' t ht S ho Z ?_⟩
  rw [hm,← Initial.Orbit.colors_project ρ,hZ.2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit
end
