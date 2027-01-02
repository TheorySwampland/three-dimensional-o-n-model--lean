module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Arc.Univariate
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! The complex Taylor coefficients are the real rows already used by the
activation program. This applies also to the explicit derivative of the
incoming letter, without choosing a second continuation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band.Extension

open Filter Metric
open Acceleration.Scalar (Hull embed embed_norm test test_embed)
open Residue (Expands)
open scoped Topology Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {x : ℝ → E} {r K L C : ℝ}

omit [CompleteSpace E] in
def row (y : ℂ → Hull E) (n : ℕ) : Hull E :=
  (n.factorial : ℂ)⁻¹ • iteratedDeriv n y 0

theorem row_eq (hr : 0 < r) {y : ℂ → Hull E} (hy : AnalyticOnNhd ℂ y (ball 0 r))
    (he : ∀ t ∈ ball (0:ℝ) r, y t = embed E (x t)) (g : Germ K x) (n : ℕ) :
    row y n = embed E (g.z n) := by
  have hp : Expands (fun t : ℝ => y t) (row y) := by
    filter_upwards [ball_mem_nhds (0:ℝ) hr] with t ht
    refine (Complex.hasSum_taylorSeries_on_ball hy.differentiableOn
      (real_point ht)).congr_fun fun j => ?_
    rw [sub_zero,smul_comm,← Complex.ofReal_pow,Complex.coe_smul]
    rfl
  have hg : Expands x g.z := g.sum
  refine congrFun (hp.unique (hg.map (embed E)) ?_) n
  filter_upwards [ball_mem_nhds (0:ℝ) hr] with t ht
  exact he t ht

variable (f : Extension r C x)

theorem original (g : Germ K x) (n : ℕ) :
    row f.path n = embed E (g.z n) :=
  row_eq (mul_pos (by norm_num) f.positive) f.analytic f.axis g n

theorem explicit (g : Motion K L x) (n : ℕ) :
    row (deriv f.path) n = embed E (g.slope.z n) :=
  row_eq (mul_pos (by norm_num) f.positive) f.analytic.deriv f.slope g.slope n

theorem evaluated (g : Germ K x) (T : E →L[ℝ] ℝ) (n : ℕ) :
    test T (row f.path n) = (T (g.z n) : ℂ) := by
  rw [f.original g,test_embed]

theorem priced (g : Germ K x) (n : ℕ) : ‖row f.path n‖ ≤ K^(n+1) := by
  rw [f.original g,embed_norm]
  exact g.bound n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band.Extension
end
