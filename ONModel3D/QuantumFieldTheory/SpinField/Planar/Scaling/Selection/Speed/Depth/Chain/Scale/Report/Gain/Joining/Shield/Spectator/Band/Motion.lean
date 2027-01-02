module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family.Series
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Take a common price for a letter and its actual time derivative on every unit direction. Postcomposition by contraction includes translation to an arbitrary site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band

open Filter
open Spectator.Family (Across)
open scoped Classical Topology NNReal

variable {B A J V W : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {x y : ℝ → V} {U : B → V} {K L : ℝ}

def Germ.congr (g : Germ K x) (he : x =ᶠ[𝓝 0] y) : Germ K y :=
  ⟨g.one,g.z,g.bound,(g.sum.and he).mono fun _ h => h.2 ▸ h.1⟩

def Germ.contract (g : Germ K x) (P : V →L[ℝ] W) (hP : ‖P‖ ≤ 1) :
    Germ K (fun t => P (x t)) :=
  let q := g.linear P le_rfl hP
  ⟨g.one,q.z,fun n => by simpa only [one_mul] using q.bound n,q.sum⟩

structure Motion (K L : ℝ) (x : ℝ → V) where
  original : Germ K x
  slope : Germ L (deriv x)

theorem along_slope [CompleteSpace V] (hU : AnalyticAt ℝ U 0) (d : B) (P : V →L[ℝ] W) :
    (fun t : ℝ => P (fderiv ℝ U (t • d) d)) =ᶠ[𝓝 0]
      deriv (fun t : ℝ => P (U (t • d))) := by
  have ht : Tendsto (fun t : ℝ => t • d) (𝓝 0) (𝓝 0) := by
    have h : AnalyticAt ℝ (fun t : ℝ => t • d) 0 := analyticAt_id.smul analyticAt_const
    simpa only [zero_smul] using h.continuousAt.tendsto
  filter_upwards [ht.eventually hU.eventually_analyticAt] with t h
  have hv : HasDerivAt (fun s : ℝ => s • d) d t := by
    simpa only [one_smul] using (hasDerivAt_id' t).smul_const d
  exact (P.hasFDerivAt.comp_hasDerivAt t
    (h.differentiableAt.hasFDerivAt.comp_hasDerivAt t hv)).deriv.symm

theorem motion [CompleteSpace V] (hU : AnalyticAt ℝ U 0)
    (δ : J → B) (hd : ∀ j, ‖δ j‖ ≤ 1) :
    ∃ K ≥ (1:ℝ), ∃ L ≥ (1:ℝ), ∀ j, ∀ (W : Type) [NormedAddCommGroup W]
      [NormedSpace ℝ W], ∀ P : V →L[ℝ] W, ‖P‖ ≤ 1 →
        Nonempty (Motion K L (fun t : ℝ => P (U (t • δ j)))) := by
  obtain ⟨K,hK,hp⟩ := (Across.line δ hU).vector hd
  obtain ⟨L,hL,hq⟩ := (Across.velocity δ hU.fderiv).vector hd
  refine ⟨K,hK,L,hL,fun j W _ _ P hP => ?_⟩
  obtain ⟨_,hp₀,⟨p⟩⟩ := hp j
  obtain ⟨_,hq₀,⟨q⟩⟩ := hq j
  exact ⟨⟨(Germ.vector hK hp₀ p).contract P hP,
    ((Germ.vector hL hq₀ q).contract P hP).congr (along_slope hU (δ j) P)⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band
end
