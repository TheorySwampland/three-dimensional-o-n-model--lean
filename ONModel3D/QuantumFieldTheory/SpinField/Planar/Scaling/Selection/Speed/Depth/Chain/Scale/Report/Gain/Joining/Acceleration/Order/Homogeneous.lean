module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order.Evaluate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Precision
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-! An equality of real readouts on an interval identifies
the full holomorphic readout on the common disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order

open Filter
open scoped Topology

open scoped NNReal ENNReal
open Finset Function

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {n k j : ℕ} {P : ℕ → Set E} {Q : ℕ → Set F} {f g : ℝ → E}
open Acceleration.Bundle (Sheet get repeatAlong)
open Acceleration.Scalar (Hull embed extend)
variable {ι : Type} {a b : ι} {U : AddSubgroup (E × E)} {V : AddSubgroup (F × F)}
    {x y : ℂ → Hull (Sheet ι E)}


variable {M H J : ℕ} {C B D γ L s r : ℝ} {d : Data E F}
    {seed : ι → ℝ → F → E} {step : ℝ → E → E}
    {m m' : ℕ → Bool}

open Metric Translation
variable (p : Scalar.Common M C B D γ L s r d seed step)


theorem real_tilt {t : ℝ} (ht : (t:ℂ) ∈ Metric.ball 0 s) (a : ι) (m : ℕ → Bool) (ℓ : F →L[ℝ] ℝ) :
    p.curve.path.tilt (read a ℓ) m t = (ℓ (p.input m t a):ℂ) := by
  rw [Family.tilt,← (p.curve.recover ht m).1,read_real]
  rfl

theorem origin_eq [CompleteSpace F] (a : ι) (ℓ ℓ' : F →L[ℝ] ℝ)
    (h : ∀ᶠ t in 𝓝 (0:ℝ), ℓ (p.input full t a) = ℓ' (p.input full t a)) :
    Set.EqOn (p.curve.path.tilt (read a ℓ) full) (p.curve.path.tilt (read a ℓ') full)
      (Metric.ball (0:ℂ) s) := by
  refine ((p.curve.path.tilt_smooth _ full).analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
    ((p.curve.path.tilt_smooth _ full).analyticOnNhd isOpen_ball)
    (convex_ball (0:ℂ) s).isPreconnected (mem_ball_self p.positive) (real_tendsto.frequently ?_)
  refine (((p.disk.and h).filter_mono nhdsWithin_le_nhds).mono fun t ht => ?_).frequently
  rw [real_tilt p ht.1,real_tilt p ht.1,ht.2]

theorem replace_target {f g : ℂ → ℂ} {u : ℕ → ℂ → ℂ} (ha : Approximation s C f u)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 s)) (he : Set.EqOn f g (Metric.ball 0 s)) :
    Approximation s C g u := by
  refine ⟨hg,ha.stage,fun n t ht => ?_⟩
  rw [← he ht]
  exact ha.error n t ht


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order
end
