module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Decoupled.Gross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Tensor

/-! Append real exterior measures on their own supported spaces. A measurable weight compensates for the price of the merged graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation.Record

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Placement (empty)
open UniqueCFT.Report (Law)
open Pairing (Two exponent)
open Real (exp)

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {B : ℝ} {X : Finset Site} {k l n : ℕ}
    {D : Record F W η θ B X} {T : Reading W} {δ r : ℝ}
    {Ω I Z : Type} [MeasurableSpace Ω] [Fintype I] [Fintype Z] [DecidableEq I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → I → Law Z}
    {q : Law (I → Z)} {c t : ℝ} {g : (I → Z) → ℝ}

open Physical.TreeLaw (gross)

variable {C ρ : ℝ} {m p : ℕ} {E : Fin p → Type}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {A : ℕ → ContinuousMultilinearMap ℝ E (N W)}

open Acceleration.Support (tensor tensor_bound)
variable {U : Type} [MeasurableSpace U] {R : Fin p → Type} [∀ i, MeasurableSpace (R i)]
    (a : ∀ i, R i)
    (ψ : U × (∀ i, R i) → W) (b : U × (∀ i, R i) → ℝ)
    (hψ : Measurable ψ) (hb : Measurable b) (h₁ : ∀ z, |b z| ≤ 1)

def attach (x : N U) : ContinuousMultilinearMap ℝ (fun i => N (R i)) (N W) :=
  (N.push ψ b hψ hb zero_le_one h₁).compContinuousMultilinearMap
    ((N.product x).compContinuousMultilinearMap (tensor a))

theorem attach_bound (x : N U) : ‖attach a ψ b hψ hb h₁ x‖ ≤ ‖x‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun y => ?_
  change ‖N.push ψ b hψ hb zero_le_one h₁ (N.product x (tensor a y))‖ ≤ _
  refine ((N.push ψ b hψ hb zero_le_one h₁).le_opNorm _).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) (N.norm_push_le ..)).trans ?_
  refine (N.norm_product_le ..).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact ((tensor a).le_opNorm y).trans
    (mul_le_of_le_one_left (prod_nonneg fun _ _ => norm_nonneg _) (tensor_bound a))

theorem attach_grade {x : N U} {used : U → ℕ}
    (hc : ∀ z, b z ≠ 0 → D.used (ψ z) ≤ used z.1) (hx : x ∈ grade used l)
    (y : ∀ i, N (R i)) : attach a ψ b hψ hb h₁ x y ∈ grade D.used l := by
  intro f hf
  change N.eval _ (N.push ψ b hψ hb zero_le_one h₁ (N.product x (tensor a y))) f = _
  rw [N.eval_push,N.eval_product]
  apply hx
  intro w hw
  rw [N.average_apply]
  refine (congrArg (N.eval _ _) (show N.slice w (N.pull ψ b hψ hb zero_le_one h₁ f) = 0 from
    Table.ext fun v => ?_)).trans (map_zero _)
  rw [N.slice_apply,N.pull_apply]
  change _ = (0:ℝ)
  by_cases h : b (w,v) = 0
  · rw [h,zero_mul]
  rw [hf _ ((hc _ h).trans hw),mul_zero]

theorem attach_zero : attach a ψ b hψ hb h₁ 0 = 0 := by
  ext1 y
  change N.push ψ b hψ hb zero_le_one h₁ (N.product 0 (tensor a y)) = 0
  rw [map_zero,_root_.zero_apply,map_zero]

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
