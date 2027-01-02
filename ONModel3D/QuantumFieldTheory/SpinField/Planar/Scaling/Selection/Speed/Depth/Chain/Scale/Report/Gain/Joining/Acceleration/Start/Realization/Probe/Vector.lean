module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Probe.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Probe.Curve

/-! The entire jet vector of the analytic direction field is obtained by applying its sampled matrix to the jet of the true arc derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Probe

open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing complexSeries)
open Selection.Valuation (reduction dot_reduction project_reduction)
open Shield.Frontier.Letter.Activation.Record.Arc (coeff expands derivative)
open Residue (Expands coeffApply)
open Filter Finset
open scoped Classical Topology

variable {ι : Type} [Fintype ι] {n : ℕ} {f g : ℝ → ℝ}

open Network.Flow (analytic_apply)
open Network.Flow.Slot.Grid (index_analytic)
open Letter.Period
open Letter.Period.Magnetic.Germ (formal specialize)
open Network.Flow.Joint.Change (array array_read)
open Network.Flow.Grade (Realizes)
open scoped Matrix
variable [DecidableEq ι] {M : ℕ} {Z : ι → MvPowerSeries ι ℝ}
    {B : (ι → ℝ) → (ι → ℝ) →L[ℝ] ι → ℝ}
    {γ : ℝ → ι → ℝ} {ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n}

theorem coordinates (v : ι → ℝ) : v = ∑ i, v i • (Pi.single i (1:ℝ) : ι → ℝ) := by
  funext j
  simp [Finset.sum_apply,Pi.single_apply]

omit [DecidableEq ι] in
theorem tangent (hγ : AnalyticAt ℝ γ 0) (i : ι) :
    Jet.dot n (jet (n+1) (fun t => γ t i)) = jet n (fun t => deriv γ t i) := by
  let p : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hg : AnalyticAt ℝ (p ∘ γ) 0 := (p.analyticAt _).comp hγ
  refine (jet_deriv hg).trans (jet_congr hg.deriv ((p.analyticAt _).comp hγ.deriv) ?_)
  filter_upwards [hγ.eventually_analyticAt] with t ht
  exact (p.hasFDerivAt.comp_hasDerivAt t ht.differentiableAt.hasDerivAt).deriv

theorem jet_field (hB : AnalyticAt ℝ B 0) (hγ : AnalyticAt ℝ γ 0) (h₀ : γ 0 = 0)
    (i : ι) :
    jet n (fun t => velocity B γ t i) =
      ∑ j, jet n (fun t => B (γ t) (Pi.single j 1) i) *
        Jet.dot n (jet (n+1) (fun t => γ t j)) := by
  have h (j) : AnalyticAt ℝ (fun t => B (γ t) (Pi.single j 1) i) 0 :=
    ((ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).analyticAt _).comp
      (analytic_apply (hB.comp_of_eq hγ h₀) analyticAt_const)
  have hd (j) : AnalyticAt ℝ (fun t => deriv γ t j) 0 :=
    ((ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ).analyticAt _).comp hγ.deriv
  have he (t) : velocity B γ t i =
      ∑ j, B (γ t) (Pi.single j 1) i * deriv γ t j := by
    unfold velocity
    conv_lhs => rw [coordinates (deriv γ t),map_sum,Finset.sum_apply]
    exact sum_congr rfl fun j _ => by rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
  simp only [he,tangent hγ]
  refine (jet_sum (h := fun j t => B (γ t) (Pi.single j 1) i * deriv γ t j)
    (fun j => (h j).mul (hd j))).trans ?_
  exact sum_congr rfl fun j _ => jet_mul (h j) (hd j)

def Sampled (γ : ℝ → ι → ℝ) (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n) : Prop :=
  ∀ {p : MvPowerSeries ι ℝ} {f : (ι → ℝ) → ℝ}, Realizes Z p f →
    specialize ψ p = jet n (f ∘ γ)

set_option maxHeartbeats 950000 in
theorem Sampled.entry (h : Sampled γ ψ) (hB : AnalyticAt ℝ B 0) (hn : n ≤ M)
    (i j : ι) :
    (Separated.along hn ψ).mapMatrix (array Z M B) i j =
      jet n (fun t => B (γ t) (Pi.single j 1) i) := by
  let f := fun y => B y (Pi.single j 1) i
  have hf : AnalyticAt ℝ f 0 := index_analytic (analytic_apply hB analyticAt_const) i
  rw [RingHom.mapMatrix_apply,Matrix.map_apply,array_read]
  change specialize ψ (formal f) = jet n (f ∘ γ)
  exact h (Realizes.make (p := formal f) hf rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Probe
end
