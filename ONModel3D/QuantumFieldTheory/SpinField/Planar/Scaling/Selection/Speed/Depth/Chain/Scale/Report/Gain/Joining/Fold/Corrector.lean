module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate

/-! Each test of the response is summed over integer translates.
The analytic operator W evaluates an arbitrary discounted pair of
sequences. A single substitution supplies the signed correction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Network Finset
open Chart.Phase (along geometric)
open scoped Topology Ring

variable {V G U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {θ : ℝ} {M : G →L[ℝ] G}

def corrector (θ : ℝ) (B : V → G →L[ℝ] G)
    (W : V → Corrections G →L[ℝ] G →L[ℝ] V) (v : V) : G →L[ℝ] V :=
  -W v (charges θ (1+B v))

structure PeriodRows (θ : ℝ) (o : V) (L : V →L[ℝ] U) {Ω : Type*} (test : Ω → U →L[ℝ] ℝ)
    (B : V → G →L[ℝ] G) (A D : V → G →L[ℝ] U)
    (W : V → Corrections G →L[ℝ] G →L[ℝ] V) : Prop where
  small : θ ∈ Set.Ioo (0:ℝ) 1
  separates : ∀ u v : U, (∀ i, test i u = test i v) → u = v
  analytic : AnalyticAt ℝ W o
  rows : ∀ᶠ v in 𝓝 o, ∀ i, ∃ Y : ℤ → G →L[ℝ] ℝ,
    HasSum Y ((test i).comp (A v)) ∧
    HasSum (fun n => Chart.Phase.folded (Y n) (B v) n) ((test i).comp (D v)) ∧
    ∀ q, HasSum (fun n => (Y n).comp (recover θ n q))
      ((test i).comp (L.comp (W v q)))

variable {o : V} {L : V →L[ℝ] U} {B : V → G →L[ℝ] G}
    {A D : V → G →L[ℝ] U} {W : V → Corrections G →L[ℝ] G →L[ℝ] V}
    {Ω : Type*} {test : Ω → U →L[ℝ] ℝ}

variable [CompleteSpace G]

theorem corrector_analytic (hθ : θ ∈ Set.Ioo (0:ℝ) 1)
    (hB : AnalyticAt ℝ B o) (h₀ : B o = 0) (hW : AnalyticAt ℝ W o) :
    AnalyticAt ℝ (corrector θ B W) o := by
  have h : AnalyticAt ℝ (fun v => 1 + B v) o := analyticAt_const.add hB
  exact (Flow.analytic_apply hW ((charges_one (period_small G hθ)).comp_of_eq h
    (by rw [h₀,add_zero]))).neg


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold
end
