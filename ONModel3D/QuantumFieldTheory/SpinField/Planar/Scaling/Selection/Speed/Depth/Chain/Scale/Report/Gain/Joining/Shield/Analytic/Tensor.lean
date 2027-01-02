module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Analytic.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Tensor
import Mathlib.Tactic.Positivity

/-! Combine the unvisited slots as one multilinear tensor. Every factor has the original disk and the cost depends only on the number of unvisited sites. -/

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

open Translation.Reversal (complexify)

variable {n : ℕ} {A : Fin n → Type} [∀ i, MeasurableSpace (A i)]
    (a₀ : ∀ i, A i) {f : ℝ → ∀ i, N (A i)}

theorem tensor_lift (v : ℂ → ∀ i, Hull (N (A i)))
    (hv : ∀ i, AnalyticOnNhd ℂ (fun z => v z i) (ball 0 s)) :
    ∃ g : ℂ → Hull (N (∀ i, A i)), AnalyticOnNhd ℂ g (ball 0 s) ∧
      (∀ z, ‖g z‖ ≤ 2^n * ∏ i, ‖v z i‖) ∧
      ∀ (z : ℂ) (x : ∀ i, N (A i)), v z = (fun i => embed _ (x i)) →
        g z = embed _ (Acceleration.Support.tensor a₀ x) := by
  let U := (embed (N (∀ i, A i))).compContinuousMultilinearMap
    (Acceleration.Support.tensor a₀)
  obtain ⟨L,hL,he⟩ := complexify U
  have hu : ‖U‖ ≤ 1 := by
    have hh : ‖embed (N (∀ i, A i))‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _
      zero_le_one fun x => by rw [one_mul,embed_norm]
    exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hh).trans (Acceleration.Support.tensor_bound a₀))
  refine ⟨fun z => L (v z),fun z hz => L.analyticAt.comp
    (analyticAt_pi_iff.mpr fun i => hv i z hz),fun z => ?_,fun z x hx => ?_⟩
  · exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (hL.trans (mul_le_of_le_one_right (by positivity) hu))
      (prod_nonneg fun _ _ => norm_nonneg _))
  change L (v z) = _
  rw [hx]
  exact he x

theorem Admits.tensor (hf : ∀ i, Admits s C (fun t => f t i)) :
    Admits s ((2*C)^n) (fun t => Acceleration.Support.tensor a₀ (f t)) := by
  choose g hg hb hr using hf
  obtain ⟨v,hv,hb',he⟩ := tensor_lift a₀ (fun z i => g i z) hg
  refine ⟨v,hv,fun z hz => (hb' z).trans ?_,?_⟩
  · rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun i _ => hb i z hz)).trans_eq (by rw [prod_const,card_univ,Fintype.card_fin])
  filter_upwards [eventually_all.mpr hr] with t ht
  exact he _ (f t) (funext ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Occupancy.Disk
end
