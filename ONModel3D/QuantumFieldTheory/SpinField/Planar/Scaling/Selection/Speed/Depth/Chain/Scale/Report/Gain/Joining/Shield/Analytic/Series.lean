module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Analytic.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Complete
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Decoupled.Complex
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Germ
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-! A uniform bound on Taylor data gives a common complex disk even when the real germs have different neighborhoods of agreement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Occupancy.Disk

open Filter Finset Metric Network Network.Flow
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Scalar (Hull embed embed_norm)
open Acceleration.Support (Space Fiber)
open scoped Classical Topology

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x y : ℝ → E} {s C K : ℝ}

set_option maxHeartbeats 1000000

open Band (Germ)

variable [CompleteSpace E] {v : ℕ → E}

theorem Admits.series (hc : 0 ≤ C) (hK : 0 ≤ K)
    (hb : ∀ j, ‖v j‖ ≤ C*K^j) (hs : s*K ≤ 1/2)
    (hr : ∀ᶠ t : ℝ in 𝓝[≠] 0, HasSum (fun j => t^j • v j) (x t)) :
    Admits s (2*C) x := by
  let U := fun (j : ℕ) (z : ℂ) => z^j • embed E (v j)
  have he (j : ℕ) (z : ℂ) (hz : z ∈ ball 0 s) :
      ‖U j z‖ ≤ C * (1/2)^j := by
    rw [show U j z = z^j • embed E (v j) from rfl,norm_smul,norm_pow,embed_norm]
    refine (mul_le_mul_of_nonneg_left (hb j) (pow_nonneg (norm_nonneg _) _)).trans ?_
    rw [mul_left_comm,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) hK)
      ((mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hz).le hK).trans hs) _) hc
  have hh (j : ℕ) : DifferentiableOn ℂ (U j) (ball 0 s) :=
    (by unfold U; fun_prop : Differentiable ℂ (U j)).differentiableOn
  have ha := Complex.differentiableOn_tsum_of_summable_norm
    (hasSum_geometric_two.summable.mul_left C) (F := U) hh isOpen_ball he
  refine ⟨_,ha.analyticOnNhd isOpen_ball,fun z hz => ?_,?_⟩
  · rw [mul_comm 2 C]
    exact tsum_of_norm_bounded (hasSum_geometric_two.mul_left C) (fun j => he j z hz)
  filter_upwards [hr] with t ht
  refine HasSum.tsum_eq ((ht.mapL (embed E)).congr_fun fun j => ?_)
  rw [map_smul]
  change (t:ℂ)^j • embed E (v j) = t^j • embed E (v j)
  rw [← Complex.ofReal_pow,Complex.coe_smul]

theorem Admits.germ (hx : Germ K x) (hs : s*K ≤ 1/2) : Admits s (2*K) x := by
  have hp := zero_le_one.trans hx.one
  exact Admits.series hp hp (v := hx.z) (fun j =>
    (hx.bound j).trans_eq (pow_succ' K j)) hs (hx.sum.filter_mono nhdsWithin_le_nhds)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Occupancy.Disk
end
