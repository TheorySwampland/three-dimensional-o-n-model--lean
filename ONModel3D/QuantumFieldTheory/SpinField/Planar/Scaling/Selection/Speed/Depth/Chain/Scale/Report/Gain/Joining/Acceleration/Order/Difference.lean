module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order.Stage
import Mathlib.Tactic.Ring

/-! The exact real equality of two local finite iterations
extends over the same disk as the analytic approximants. -/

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

variable [CompleteSpace E] {R : Range E F} (ℓ : E →L[ℝ] ℝ)


variable (h : R.Laws H J d (seed a) (seed b) step)
    (h₀ : ∀ i, seed i 0 0 = 0) (hz : step 0 0 = 0)
    (hm : ∀ i < J, m i = m' i) (hn : 3*n ≤ H) (hj : j+n ≤ J)
    (he : ∀ z ∈ R.high 0 j, ℓ z.1 = ℓ z.2)
include h h₀ hz hm hn hj he

theorem estimate_eq :
    Set.EqOn (estimate p ℓ a m j n) (estimate p ℓ b m' j n) (Metric.ball 0 s) := by
  have hl := Range.localize p h h₀ hz hm
  have hs := hl.stage n (a := 0) (j := j) (by omega) hj
  obtain ⟨u,v,hu,hv,_,_,ht⟩ := hl.activity hs (Nat.zero_le H) (Nat.le_of_add_right_le hj) le_rfl
  dsimp only at hu hv
  refine ((estimate_smooth p ℓ).analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
    ((estimate_smooth p ℓ).analyticOnNhd isOpen_ball)
    (convex_ball (0:ℂ) s).isPreconnected (mem_ball_self p.positive) (real_tendsto.frequently ?_)
  refine ((ht.filter_mono nhdsWithin_le_nhds).mono fun t ht => ?_).frequently
  change read a ℓ ((p.curve.path.process m).activity ((p.curve.path.process m).stage n) j t) =
    read b ℓ ((p.curve.path.process m').activity ((p.curve.path.process m').stage n) j t)
  rw [hu,hv,read_real,read_real]
  exact congrArg Complex.ofReal (he _ ht)

theorem difference {t : ℂ} (ht : t ∈ Metric.ball 0 s) :
    ‖value p ℓ a m j t - value p ℓ b m' j t‖ ≤
      4*‖ℓ‖*price C L*rate B D γ^j / 2^n := by
  have heq := estimate_eq p ℓ h h₀ hz hm hn hj he ht
  have hh := value_error p ℓ b m' j n ht
  rw [← heq,norm_sub_rev] at hh
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (value_error p ℓ a m j n ht) hh).trans_eq (by ring))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order
end
