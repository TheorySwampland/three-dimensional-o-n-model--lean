module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Analytic.Lift
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Complexify the normal product with a uniform disk and a bound independent of the underlying spaces. -/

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

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1024

open Acceleration.Scalar (line line_bound line_embed lifted)
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedSpace ℂ Z] [IsScalarTower ℝ ℂ Z]

theorem first_factor (f : E →L[ℝ] Z) (hf : ∀ a, ‖f a‖ ≤ 2 * ‖a‖)
    {u : ℂ → Hull E} (hu : AnalyticOnNhd ℂ u (ball 0 s)) :
    ∃ w : ℂ → Z, AnalyticOnNhd ℂ w (ball 0 s) ∧ (∀ z, ‖w z‖ ≤ 4 * ‖u z‖) ∧
      ∀ z a, u z = embed E a → w z = f a := by
  have h : ‖line f‖ ≤ 4 := (line_bound f).trans ((mul_le_mul_of_nonneg_left
    (f.opNorm_le_bound zero_le_two hf) zero_le_two).trans_eq (by norm_num))
  refine ⟨line f ∘ u,fun z hz => ((line f).analyticAt _).comp (hu z hz),
    fun z => (line f).le_of_opNorm_le h _,fun z a ha => ?_⟩
  rw [Function.comp_apply,ha,line_embed]

theorem pair_lift (f : E →L[ℝ] G →L[ℝ] Y) (j : Y →L[ℝ] Z)
    (hf : ∀ a b, ‖j (f a b)‖ ≤ ‖a‖ * ‖b‖)
    {u : ℂ → Hull E} {v : ℂ → Hull G} (hu : AnalyticOnNhd ℂ u (ball 0 s))
    (hv : AnalyticOnNhd ℂ v (ball 0 s)) :
    ∃ w : ℂ → Z, AnalyticOnNhd ℂ w (ball 0 s) ∧ (∀ z, ‖w z‖ ≤ 4 * ‖u z‖ * ‖v z‖) ∧
      ∀ z a b, u z = embed E a → v z = embed G b → w z = j (f a b) := by
  let L := (ContinuousLinearMap.compL ℝ G Y Z j).comp f
  let U := (lifted (E := G) (G := Z)).comp L
  have hU (a : E) : ‖U a‖ ≤ 2 * ‖a‖ := by
    change ‖line (L a)‖ ≤ _
    exact (line_bound _).trans (mul_le_mul_of_nonneg_left
      ((L a).opNorm_le_bound (norm_nonneg _) (hf a)) zero_le_two)
  obtain ⟨w,hw,h,he⟩ := first_factor U hU hu
  refine ⟨fun z => w z (v z),fun z hz =>
    ((ContinuousLinearMap.id ℂ (Hull G →L[ℂ] Z)).analyticAt_bilinear _).comp
      ((hw z hz).prod (hv z hz)),fun z => (w z).le_of_opNorm_le (h z) _,
    fun z a b ha hb => ?_⟩
  change w z (v z) = _
  rw [he z a ha,hb]
  exact line_embed (L a) b

variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {f : ℝ → N A} {g : ℝ → N B}

theorem Admits.product (hf : Admits s C f) (hg : Admits s K g) :
    Admits s (4*C*K) (fun t => N.product (f t) (g t)) := by
  obtain ⟨u,hu,h₁,hu'⟩ := hf
  obtain ⟨v,hv,h₂,hv'⟩ := hg
  obtain ⟨w,hw,h,he⟩ := pair_lift N.product (embed (N (A × B)))
    (fun a b => by rw [embed_norm]; exact N.norm_product_le a b) hu hv
  refine ⟨w,hw,fun z hz => ?_,?_⟩
  · have hC := (norm_nonneg _).trans (h₁ z hz)
    exact (h z).trans (mul_le_mul (mul_le_mul_of_nonneg_left (h₁ z hz) (by norm_num))
      (h₂ z hz) (norm_nonneg _) (by positivity))
  filter_upwards [hu',hv'] with t ht ht'
  exact he t _ _ ht ht'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Occupancy.Disk
end
