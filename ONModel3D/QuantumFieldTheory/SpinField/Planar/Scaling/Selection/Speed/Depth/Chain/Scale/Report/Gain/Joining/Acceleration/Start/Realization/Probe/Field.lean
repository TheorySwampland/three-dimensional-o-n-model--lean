module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Probe.Euler

/-! The backward detector and the actual change of frame supply an analytic velocity matrix. The identity is required only on stationary Euler velocities. -/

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

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {n M : ℕ} {Z : ι → MvPowerSeries ι ℝ}

open Module
open Letter.Period.Magnetic
open Separated (along speed)
open Network.Flow.Joint.Arc (sources backward_analytic)
variable {I : ι → MvPowerSeries ι ℝ}
    {B : (ι → ℝ) → (ι → ℝ) →L[ℝ] ι → ℝ}
    {A : ∀ M, Matrix ι ι (Separated.Quotient Z M)}

structure Driven (Z I : ι → MvPowerSeries ι ℝ)
    (A : ∀ M, Matrix ι ι (Separated.Quotient Z M))
    (B : (ι → ℝ) → (ι → ℝ) →L[ℝ] ι → ℝ) : Prop where
  analytic : AnalyticAt ℝ B 0
  euler_eq : ∀ M n (hn : n ≤ M) (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n),
    (Separated.along hn ψ).mapMatrix (array Z M B) *ᵥ Separated.speed ψ =
      (Separated.along hn ψ).mapMatrix (A M) *ᵥ fun i => euler n (specialize ψ (I i))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : Basis ι ℝ E) (J : (ι → ℝ) ≃L[ℝ] E)
    (P : (ι → ℝ) → (ι → ℝ) →L[ℝ] E)
    (C : (ι → ℝ) → (ι → ℝ) →L[ℝ] ι → ℝ)

def field (z : ι → ℝ) := (C z).comp (backward e J P z)

theorem driven (hp : AnalyticAt ℝ P 0) (hj : P 0 = J.toContinuousLinearMap)
    (hC : AnalyticAt ℝ C 0)
    (W : ∀ M, Letter.Period.Metric.Change ι (Separated.Quotient Z M))
    (L : ∀ M, Matrix ι ι (Separated.Quotient Z M))
    (hc : ∀ M, array Z M C * (W M).val = A M)
    (hI : ∀ M n (hn : n ≤ M) (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n),
      (Separated.along hn ψ).mapMatrix (L M) *ᵥ Separated.speed ψ =
        fun i => euler n (specialize ψ (I i)))
    (he : ∀ M n (hn : n ≤ M) (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n),
      (Separated.along hn ψ).mapMatrix ((detector e Z M hp hj * W M).val * L M) *ᵥ Separated.speed ψ =
        Separated.speed ψ) : Driven Z I A (field e J P C) := by
  refine ⟨Chart.analytic_comp hC (backward_analytic e hp hj),?_⟩
  intro M n hn ψ
  rw [← hI M n hn ψ]
  exact (sources e hp hj Z M (W M) (Separated.along hn ψ) hC (hc M) (Separated.speed ψ)
    (L := L M) (he M n hn ψ)).2

theorem Driven.dot (h : Driven Z I A B) (hn : n+1 ≤ M)
    (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet (n+1)) :
    let φ := (RealJet.project n).comp ψ
    let r := Separated.along ((Nat.le_succ n).trans hn) φ
    r.mapMatrix (array Z M B) *ᵥ (fun i => Jet.dot n (position ψ i)) =
      r.mapMatrix (A M) *ᵥ (fun i => Jet.dot n (specialize ψ (I i))) :=
  cancel_matrix hn ψ (x := position ψ) (y := fun i => specialize ψ (I i))
    (h.euler_eq M (n+1) hn ψ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Probe
end
