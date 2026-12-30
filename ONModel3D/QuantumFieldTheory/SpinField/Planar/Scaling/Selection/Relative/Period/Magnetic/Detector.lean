module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Observation
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! Differentiate the detector in a larger width than the magnetic
table. The width reserved for this derivative is fixed before taking
any directional word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic

open Chart Set Filter Module
open Network.Flow (Response)
open scoped Topology

variable {Ω G E : Type} [MeasurableSpace Ω] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {c : Ω → ℝ} {hc : ∀ ω, 0 ≤ c ω} {hm : Measurable c}
    {o : ℝ → Network.Table.Map Ω} {ρ K β : ℝ}
    (R : Response G c hc hm o 0 1 ρ K)
    {P : Network.Table.Map Ω → G →L[ℝ] E} {J : G ≃L[ℝ] E}
    {N : Network.Table.Map Ω → G →L[ℝ] G}

variable {γ : ℝ} {D : Network.Table.Map Ω → E}

def detector (β γ : ℝ) (D : Network.Table.Map Ω → E) (x : Network.Table.Map Ω) :
    G →L[ℝ] E :=
  (fderiv ℝ D (Network.Table.relax c hc hm β γ x)).comp (R.map β γ x)

theorem detector_base (hβ : 0 ≤ β) (hγ : β ≤ γ) (hu : γ ≤ 1) :
    detector R β γ D (o β) = (fderiv ℝ D (o γ)).comp (R.map β γ (o β)) := by
  rw [detector,R.reference _ _ hβ hγ hu]

variable [CompleteSpace E]

theorem detector_analytic (hβ : 0 ≤ β) (hγ : β < γ) (hu : γ ≤ 1)
    (hd : AnalyticAt ℝ D (o γ)) : AnalyticAt ℝ (detector R β γ D) (o β) := by
  obtain ⟨q,hq,_⟩ := (R.bound β γ hβ hγ hu).1
  exact analytic_comp
    (hd.fderiv.comp_of_eq ((Network.Table.relax c hc hm β γ).analyticAt _)
      (R.reference _ _ hβ hγ.le hu))
    (show AnalyticAt ℝ (R.map β γ) (o β) from ⟨q,_,hq⟩)

variable [CompleteSpace G] {ι : Type} [Fintype ι] (b : Basis ι ℝ E)
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A single change of coordinates controls both the matrix read from
the period equation and the full table of directional derivatives. -/
theorem network_bounds (hβ : 0 < β) (hγ : β < γ) (hu : γ ≤ 1)
    (e : Chart.Equation (o γ) G X Y) (hd : AnalyticAt ℝ D (o γ))
    (hj : (fderiv ℝ D (o γ)).comp (R.map β γ (o β)) = J.toContinuousLinearMap) :
    let P := detector R β γ D
    let N := e.period ∘ Network.Table.relax c hc hm β γ
    Selection.Scale.OneLoss (observation R b β J P N) ∧
      Extension.Bounded (reading (entry R b β J P id)) (fun t => (some t,[])) (fun _ => 1) := by
  have h := detector_analytic R hβ.le hγ hu hd
  have hJ := (detector_base (D := D) R hβ.le hγ.le hu).trans hj
  have hn := e.period_analytic.comp_of_eq ((Network.Table.relax c hc hm β γ).analyticAt _)
    (R.reference _ _ hβ.le hγ.le hu)
  exact ⟨one_loss R b hβ (hγ.le.trans hu) h hJ hn,
    bounded R b hβ (hγ.le.trans hu) h hJ analyticAt_id⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic
end
