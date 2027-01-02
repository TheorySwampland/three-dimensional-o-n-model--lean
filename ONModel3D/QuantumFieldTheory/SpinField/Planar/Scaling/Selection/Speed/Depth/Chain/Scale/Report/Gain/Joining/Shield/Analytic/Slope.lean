module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Analytic.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.DirectionAt
import Mathlib.Tactic.Positivity

/-! Continue each real tilt quotient through zero by its divided difference. The original disk estimate controls the value at the removable point as well. -/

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

open Translation (Tilt)
open Activation.Record (wordSlope wordCharge)

variable {A : Type} [MeasurableSpace A] {T : Tilt A}
    {R D : ℝ} (hT : T.Disk R D) (hs : s ≤ R)
    {Y W U : Finset Site}

include hT hs in
theorem divided (i : Site) (w : A) :
    AnalyticOnNhd ℂ (dslope (T.u i w) 0) (ball 0 s) ∧
      ∀ z ∈ ball (0:ℂ) s, ‖dslope (T.u i w) 0 z‖ ≤ D := by
  have ha : AnalyticOnNhd ℂ (dslope (T.u i w) 0) (ball 0 R) :=
    fun z hz => ((hT.smooth i w).analyticOnNhd isOpen_ball z hz).dslope 0
  have he (z : ℂ) (hz : z ∈ ball 0 R) (hn : z ≠ 0) :
      ‖dslope (T.u i w) 0 z‖ ≤ D := by
    have hu := sub_smul_dslope (T.u i w) 0 z
    rw [T.zero,sub_zero,sub_zero] at hu
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hn)
    rw [← norm_smul,hu,mul_comm _ D]
    exact hT.bound _ _ _ hz
  refine ⟨fun z hz => ha z (ball_subset_ball hs hz),fun z hz => ?_⟩
  by_cases hn : z = 0
  · subst z
    have hh := (ha 0 (mem_ball_self hT.pos)).continuousAt.norm.tendsto
    apply le_of_tendsto (hh.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ))))
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0:ℂ) hT.pos),self_mem_nhdsWithin]
      with x hx hx'
    exact he x hx hx'
  exact he z (ball_subset_ball hs hz) hn

theorem divided_real (T : Tilt A) (i : Site) (w : A) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, dslope (T.u i w) 0 (t:ℂ) = (wordSlope T t i w : ℂ) := by
  filter_upwards [(T.real i w).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hn
  have he := sub_smul_dslope (T.u i w) 0 (t:ℂ)
  rw [T.zero,sub_zero,sub_zero,smul_eq_mul] at he
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (show t ≠ 0 from hn))
  rw [he,wordSlope,← Complex.ofReal_mul,mul_div_cancel₀ _ (show t ≠ 0 from hn)]
  exact Complex.ext rfl ht

def direction (T : Tilt A) (Y : Finset Site) (w : ↥Y → A) (z : ℂ) :=
  ∏ i : ↥Y, dslope (T.u i.val (w i)) 0 z

include hT hs in
theorem word (w : ↥Y → A) :
    AnalyticOnNhd ℂ (direction T Y w) (ball 0 s) ∧
      (∀ z ∈ ball (0:ℂ) s, ‖direction T Y w z‖ ≤ D^Y.card) ∧
        ∀ᶠ t : ℝ in 𝓝[≠] 0, direction T Y w t = (wordCharge (wordSlope T t) Y w : ℂ) := by
  refine ⟨fun z hz => analyticAt_fun_prod _ (fun i _ =>
    (divided hT hs i.val (w i)).1 z hz),fun z hz => ?_,?_⟩
  · rw [direction,norm_prod]
    refine (prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun i _ => (divided hT hs i.val (w i)).2 z hz)).trans_eq ?_
    rw [prod_const,card_univ,Fintype.card_coe]
  filter_upwards [eventually_all.mpr fun i : ↥Y => divided_real T i.val (w i)] with t ht
  rw [direction,wordCharge,Complex.ofReal_prod]
  exact prod_congr rfl fun i _ => ht i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Occupancy.Disk
end
