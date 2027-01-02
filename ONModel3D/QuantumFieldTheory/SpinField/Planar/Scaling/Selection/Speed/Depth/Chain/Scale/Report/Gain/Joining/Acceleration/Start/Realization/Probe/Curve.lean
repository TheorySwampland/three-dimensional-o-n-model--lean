module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Probe.Field
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Compose the normalized field with the genuine tangent vector. A parametrized chart gives a single analytic family linear in the chosen direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Probe

open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Selection.Return.Local.Response (euler_dot project_parameter)
open Letter.Period
open Letter.Period.Magnetic.Germ (specialize)
open Network.Flow.Joint.Change (array array_read)
open Network.Flow.Joint.Arc (backward detector)
open Measured (euler)
open MvPowerSeries
open scoped Classical Matrix

variable {ι : Type} [Fintype ι]
    {n M : ℕ} {Z : ι → MvPowerSeries ι ℝ}

open Module
open Letter.Period.Magnetic
open Separated (along speed)
open Network.Flow.Joint.Arc (sources backward_analytic)
variable {I : ι → MvPowerSeries ι ℝ}
    {B : (ι → ℝ) → (ι → ℝ) →L[ℝ] ι → ℝ}
    {A : ∀ M, Matrix ι ι (Separated.Quotient Z M)}

open Filter
open scoped Topology

def velocity (B : (ι → ℝ) → (ι → ℝ) →L[ℝ] ι → ℝ) (γ : ℝ → ι → ℝ) (t : ℝ) :=
  B (γ t) (deriv γ t)

theorem analytic_velocity {γ : ℝ → ι → ℝ} (hB : AnalyticAt ℝ B 0)
    (hγ : AnalyticAt ℝ γ 0) (h₀ : γ 0 = 0) : AnalyticAt ℝ (velocity B γ) 0 :=
  Network.Flow.analytic_apply (hB.comp_of_eq hγ h₀) hγ.deriv

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {π : X → ι → ℝ}

def vector (B : (ι → ℝ) → (ι → ℝ) →L[ℝ] ι → ℝ) (π : X → ι → ℝ) (x : X) :=
  (B (π x)).comp (fderiv ℝ π x)

theorem analytic_vector (hB : AnalyticAt ℝ B 0)
    (hπ : AnalyticAt ℝ π 0) (h₀ : π 0 = 0) : AnalyticAt ℝ (vector B π) 0 :=
  Chart.analytic_comp (hB.comp_of_eq hπ h₀) hπ.fderiv

theorem vector_line (hπ : AnalyticAt ℝ π 0) (v : X) :
    (fun t : ℝ => vector B π (t • v) v) =ᶠ[𝓝 0]
      velocity B (fun t : ℝ => π (t • v)) := by
  have ht : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
    have h : AnalyticAt ℝ (fun t : ℝ => t • v) 0 := analyticAt_id.smul analyticAt_const
    simpa only [zero_smul] using h.continuousAt.tendsto
  filter_upwards [ht.eventually hπ.eventually_analyticAt] with t h
  have hv : HasDerivAt (fun s : ℝ => s • v) v t := by
    simpa only [one_smul] using (hasDerivAt_id' t).smul_const v
  exact congrArg (B (π (t • v)))
    (h.differentiableAt.hasFDerivAt.comp_hasDerivAt t hv).deriv.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Probe
end
