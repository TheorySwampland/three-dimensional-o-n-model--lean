module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Analytic.Series
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Continue each real pin curve on the common interval by uniqueness.
The complex extension agrees everywhere on the interval, including its
first derivative, and has Cauchy bounds around every point of the inner disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band

open Filter Metric
open Acceleration.Scalar (Hull embed)
open Shield.Frontier.Letter.Activation.Route.Trace.Occupancy.Disk (Admits)
open scoped Topology Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ℝ → E} {r K C : ℝ}

structure Extension (r C : ℝ) (x : ℝ → E) where
  positive : 0 < r
  regular : AnalyticOnNhd ℝ x (ball 0 (3*r))
  path : ℂ → Hull E
  analytic : AnalyticOnNhd ℂ path (ball 0 (3*r))
  bound : ∀ z ∈ ball (0:ℂ) (3*r), ‖path z‖ ≤ C
  axis : ∀ t ∈ ball (0:ℝ) (3*r), path t = embed E (x t)

namespace Extension

theorem real_point {t : ℝ} (ht : t ∈ ball (0:ℝ) r) : (t:ℂ) ∈ ball (0:ℂ) r := by
  simpa only [Metric.mem_ball,dist_zero_right,Complex.norm_real] using ht

theorem of_germ [CompleteSpace E] (g : Germ K x) (hr : 0 < r)
    (hK : 3*r*K ≤ 1/2) (hx : AnalyticOnNhd ℝ x (ball 0 (3*r))) :
    Nonempty (Extension r (2*K) x) := by
  obtain ⟨y,hy,hb,he⟩ := Admits.germ g hK
  have ha : AnalyticOnNhd ℝ (fun t : ℝ => y t) (ball 0 (3*r)) :=
    fun t ht => (hy _ (real_point ht)).restrictScalars.comp (Complex.ofRealCLM.analyticAt t)
  have ht : AnalyticOnNhd ℝ (fun t => embed E (x t)) (ball 0 (3*r)) :=
    fun t h => ((embed E).analyticAt _).comp (hx t h)
  have h₀ : (0:ℝ) ∈ ball 0 (3*r) := mem_ball_self (by positivity)
  have h := ha.eqOn_of_preconnected_of_frequently_eq ht
    (convex_ball (0:ℝ) (3*r)).isPreconnected h₀ he.frequently
  exact ⟨⟨hr,hx,y,hy,hb,fun _ hs => h hs⟩⟩

variable (f : Extension r C x)

theorem slope (t : ℝ) (ht : t ∈ ball (0:ℝ) (3*r)) :
    deriv f.path (t:ℂ) = embed E (deriv x t) := by
  have h : HasDerivAt (fun t' : ℝ => f.path t') (deriv f.path (t:ℂ)) t := by
    simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,one_smul] using!
      (f.analytic _ (real_point ht)).differentiableAt.hasDerivAt.scomp t
        (Complex.ofRealCLM.hasDerivAt (x := t))
  refine h.unique (((embed E).hasFDerivAt.comp_hasDerivAt t
    (f.regular t ht).differentiableAt.hasDerivAt).congr_of_eventuallyEq ?_)
  filter_upwards [isOpen_ball.eventually_mem ht] with t' ht'
  exact f.axis t' ht'

theorem cauchy [CompleteSpace E] (z : ℂ) (hz : ‖z‖ ≤ r) (n : ℕ) :
    ‖iteratedDeriv n f.path z‖ ≤ n.factorial * C / r^n := by
  have hs : closedBall z r ⊆ ball (0:ℂ) (3*r) :=
    closedBall_subset_ball' (by rw [dist_zero_right]; linarith only [hz,f.positive])
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n f.positive
    (f.analytic.differentiableOn.diffContOnCl_ball hs)
    (fun w hw => f.bound w (hs (sphere_subset_closedBall hw)))

end Extension

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band
end
