module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order.Homogeneous
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On the whole disk a finite sweep has identical low output. Two applications of the contraction error then control the selected solution. -/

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


open Translation Metric

variable [CompleteSpace E] [CompleteSpace F] {R : Range E F}
    (p : Scalar.Common M C B D γ L s r d seed step)

variable (h : R.Laws H J d (seed a) (seed b) step)
    (h₀ : ∀ i, seed i 0 0 = 0) (hz : step 0 0 = 0)
    (hm : ∀ i < J, m i = m' i) (hn : 3*n ≤ H) (hj : n ≤ J)
    (ℓ : F →L[ℝ] ℝ) (he : ∀ z ∈ R.low 0 0, ℓ z.1 = ℓ z.2)
include h h₀ hz hm hn hj he

omit [CompleteSpace F] in
theorem input_stage :
    Set.EqOn (p.curve.path.approximation (read a ℓ) m n)
      (p.curve.path.approximation (read b ℓ) m' n) (Metric.ball 0 s) := by
  have hl := Range.localize p h h₀ hz hm
  have hs := (hl.stage n (a := 0) (j := 0) (by omega) (by omega)).start
  obtain ⟨u,v,hu,hv,_,_,ht⟩ := hs
  have hd (i : ι) (m : ℕ → Bool) :
      AnalyticOnNhd ℂ (p.curve.path.approximation (read i ℓ) m n) (Metric.ball 0 s) :=
    ((read i ℓ).differentiable.comp_differentiableOn
      (p.curve.path.patch.smooth m n).tilt).analyticOnNhd isOpen_ball
  refine (hd _ _).eqOn_of_preconnected_of_frequently_eq (hd _ _)
    (convex_ball (0:ℂ) s).isPreconnected (mem_ball_self p.positive) (real_tendsto.frequently ?_)
  refine ((ht.filter_mono nhdsWithin_le_nhds).mono fun t ht => ?_).frequently
  change read a ℓ ((p.curve.path.process m).stage n t).v =
    read b ℓ ((p.curve.path.process m').stage n t).v
  change ∀ t : ℝ, ((p.curve.path.process m).stage n t).v = embed _ (u t) at hu
  change ∀ t : ℝ, ((p.curve.path.process m').stage n t).v = embed _ (v t) at hv
  rw [hu,hv,read_real,read_real]
  exact congrArg Complex.ofReal (he _ ht)

theorem tilt_difference {t : ℂ} (ht : t ∈ Metric.ball 0 s) :
    ‖p.curve.path.tilt (read a ℓ) m t - p.curve.path.tilt (read b ℓ) m' t‖ ≤
      2*‖ℓ‖*price C L / 2^n := by
  have hh (x : ι) (m : ℕ → Bool) :=
    p.curve.path.approximate (read x ℓ) m le_rfl
      (mul_le_mul_of_nonneg_right (read_bound x ℓ) (price_pos _ p.curve.path.patch.cost).le)
  have ha := (hh a m).error n t ht
  have hb := (hh b m').error n t ht
  rw [← input_stage p h h₀ hz hm hn hj ℓ he ht,norm_sub_rev] at hb
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add ha hb).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order
end
