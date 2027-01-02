module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Stationary.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Magnetic.Replacement

/-! Use the measured magnetic dimension in the analytic starting family before applying attraction. This keeps the initial and limiting laws at the same dimension. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit

open Filter Network Network.Flow
open Slot (Mass dimension)
open Network.Eliminate (low)
open Calibration.High (Supply)
open Calibration.High.Interpret (Stamp)
open Letter.Period.Magnetic.Report (Step)
open Recovery.Letter.Restart.Symmetry (Group3)
open Critical.Interaction (Kernel UnitTwoPoint)
open scoped Topology Classical

variable {κ A Θ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype A] [Fintype Θ] {Q : FieldLaw 2} {Δ p d u σ : ℝ}
    [FiniteDimensional ℝ (low Q Δ p)] {θ : Wide}
    (X : Supply κ Q Δ p d u θ)
    {m : ℕ} (S : Step X.F u Δ σ m A Θ)
    (P : (A → Mass X.F u) →L[ℝ] (A → Mass X.F u))
    {Y : ℝ → A → Mass X.F u}
    {U : Table.Map X.F.Tone → A → Mass X.F u}

local notation "δ" => dimension X.o θ

set_option maxHeartbeats 900000
set_option maxRecDepth 4096

theorem capture (hb : S.op.base = X.base)
    (hY : AnalyticAt ℝ Y Δ) (hA : Calibration.Stationary.Attracts S P (P (Y Δ)) U) :
    ∀ᶠ v in 𝓝 X.base,
      Tendsto (fun n => (S.action P v)^[n] (P (Y (δ v)))) atTop (𝓝 (U v)) := by
  let f := fun v => P (Y (δ v))
  have h₀ : δ X.base = Δ := X.gauge.height
  have hc : ContinuousAt f S.op.base := by
    rw [hb]
    have h₁ : ContinuousAt (dimension X.o θ) X.base :=
      X.gauge.dimension_analytic.continuousAt
    have h₂ : ContinuousAt Y (δ X.base) := h₀.symm ▸ hY.continuousAt
    exact P.continuous.continuousAt.comp (h₂.comp h₁)
  have he : f S.op.base = P (Y Δ) := by unfold f; rw [hb,h₀]
  have ht := hA f hc he
  rwa [hb] at ht

theorem capture_stamp (hσ : 0 < σ) (hb : S.op.base = X.base)
    (hY : AnalyticAt ℝ Y Δ) (hA : Calibration.Stationary.Attracts S P (P (Y Δ)) U) :
    ∀ᶠ v in 𝓝 X.base, ∀ s : Stamp X.h X.m.a X.o v,
      ∀ {K : Kernel 2} {z : ℝ}, Mark.Agrees s.L K z →
      Mobius.Table.Symmetric K → UnitTwoPoint K z →
      |z-Δ| ≤ σ ∧ Tendsto (fun n => (S.action P v)^[n] (P (Y z))) atTop (𝓝 (U v)) := by
  have ht : Tendsto (dimension X.o θ) (𝓝 X.base) (𝓝 Δ) := by
    have hd : ContinuousAt (dimension X.o θ) X.base := X.gauge.dimension_analytic.continuousAt
    have ht₀ := hd.tendsto
    rwa [show δ X.base = Δ from X.gauge.height] at ht₀
  filter_upwards [capture X S P hb hY hA,Calibration.High.Leading.sensor X,
    Metric.tendsto_nhds.mp ht σ hσ] with v hv hs hδ s K z ha hx hu
  have he := (hs s ha hx hu).2
  rw [← he]
  exact ⟨by simpa only [Real.dist_eq] using hδ.le,hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit
end
