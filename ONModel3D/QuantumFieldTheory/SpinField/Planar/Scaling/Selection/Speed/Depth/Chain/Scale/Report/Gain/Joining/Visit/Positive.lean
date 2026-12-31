module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Cylinder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Physical

/-! A single spherical experiment supplies the positive field and
the finite measurements, at a common calibration ceiling. The moment
and orbit tests are imposed on its generated field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure

open Filter Critical Stress Reference
open Critical.Interaction (Kernel Conformal)
open Equator.Rigid (normalizedLaw)
open Network.Flow (Wide)
open Network.Flow.Slot (Mass)
open scoped Topology

variable {I W : Type} [Fintype I] [MetricSpace W] {a : Schedule} {R : Mesh I W}
    {Q : FieldLaw 2} {p : Seminorm ℝ (SpinTest 2)}
    {M : SpinTest 2 → ℝ} {d D τ Δ : ℝ} {J : Kernel 2}
    {A κ : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {K : Channel m A} {V : Reader A} {F : Network.Flow.Frame κ} {u : ℝ}

local notation "X" => Network.Table.Map F.Tone
local notation "Y" => (A → Mass F u)

theorem Aligned.actual_reports (h : Aligned a R (normalizedLaw Q) p d M)
    (hD : 0 ≤ D) (ht : 0 < τ) (he : R.Decay p D τ)
    (hs : Smooth J) (hc : Conformal J Δ)
    (hA : 1 ≤ F.protect) (hp : 0 < u) (hu : u < 1/2) (η : Wide) (o : F.Tables)
    (hr : Meet.Restart.Regular V)
    {f : Y → Y} {w v : Y} (hv : Tendsto (fun n => f^[n] w) atTop (𝓝 v)) (x : X)
    (hμ : ∀ μ, Generates (line M) μ → RepresentsCompactMoments μ J ∧
      Interaction.OrthogonalLaw μ ∧ ∃ k : ℕ, K.advance^[k] (V.initial μ) = Letter.Period.Magnetic.Cylinder.cylinder hA hp hu η o x w)
    (hstep : ∀ n, K.advance (Letter.Period.Magnetic.Cylinder.cylinder hA hp hu η o x (f^[n] w)) =
      Letter.Period.Magnetic.Cylinder.cylinder hA hp hu η o x (f^[n+1] w)) :
    Letter.Stationary.FiniteAt K V M (Letter.Period.Magnetic.Cylinder.cylinder hA hp hu η o x v) ∧
      ∀ μ, Generates (line M) μ → Physical Q p a.ceiling (line M) μ J Δ ∧
        Interaction.OrthogonalLaw μ := by
  constructor
  · obtain ⟨μ,hg,_⟩ := h.calibration.trials.realize
    obtain ⟨hm,ho,k,h₀⟩ := hμ μ hg
    have ht' := (Coordinate.symmetries hg (covariance hg hm hc) ho).1
    exact Letter.Period.Magnetic.Cylinder.finite hA hp hu η o h.calibration ht' hg hr
      hv x k h₀ hstep
  intro μ hg
  obtain ⟨hm,ho,_⟩ := hμ μ hg
  exact ⟨⟨h.experiment (fun _ => .rfl) hD ht he,hm,hs,hc⟩,ho⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
