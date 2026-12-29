module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior.Feedback.Conditional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coefficient.Transpose
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Variation.Reverse

/-! The finite feedback is a conditional covariance on the actual paired law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior

open Finset MeasureTheory Reference
open Meet.Taylor (table kernel)
open Recovery.Layer.Band
open Recovery.Layer.Band.Tree (word word_measurable)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {r : ℕ} {K : Channel (width r) A} {q : Letters A}

private theorem joint_mean (hc : Meet.Mixing.Interior K) (hq : ∀ W x, 0 < entries q W x)
    (s : ℕ) (F : Word A (Tree.combine s r) → Word A s → ℝ) :
    (∫ e, F (word (Tree.combine s r) Prod.fst e) (word s Prod.snd e)
      ∂Tree.pair (Meet.Terminal.rule hc) q.toMeasure) =
      (table q hq (box (Tree.combine s r))).mean
        (fun x => ((kernel (Meet.Terminal.support hc s)) x).mean (F x)) := by
  let T := Meet.Terminal.rule hc
  let μ := Tree.pair T q.toMeasure
  let a : (Site → A) × (Site → A) → Word A (Tree.combine s r) := word _ Prod.fst
  let b : (Site → A) × (Site → A) → Word A s := word _ Prod.snd
  let R := fun e => (a e, b e)
  let g : Word A (Tree.combine s r) × Word A s → ℝ := fun e => F e.1 e.2
  have hR : Measurable R := (word_measurable _ measurable_fst).prodMk (word_measurable _ measurable_snd)
  change (∫ e, g (R e) ∂μ) = _
  rw [← integral_map hR.aemeasurable (measurable_of_finite g).aestronglyMeasurable,
    integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
  simp only [Law.mean, Finset.mul_sum, smul_eq_mul]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [map_measureReal_apply hR (measurableSet_singleton (x, y))]
  have hxy : R ⁻¹' {(x, y)} = {e | a e = x ∧ b e = y} := by
    ext e
    change (a e, b e) = (x, y) ↔ a e = x ∧ b e = y
    exact ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩, fun h => by rw [h.1, h.2]⟩
  rw [hxy, Tree.linked_pair T q.toMeasure s x y, Tree.first_mass]
  exact mul_assoc _ _ _

theorem feedback (hc : Meet.Mixing.Interior K) (hq : ∀ W x, 0 < entries q W x)
    (s : ℕ) (F G : Word A (Tree.combine s r) → ℝ) :
    let V := box (Tree.combine s r)
    let hK := Meet.Terminal.support hc s
    let μ := Tree.pair (Meet.Terminal.rule hc) q.toMeasure
    let X : (Site → A) × (Site → A) → ℝ := F ∘ word (Tree.combine s r) Prod.fst
    let Y : (Site → A) × (Site → A) → ℝ := G ∘ word (Tree.combine s r) Prod.fst
    let Z := MeasurableSpace.comap (word s Prod.snd) inferInstance
    Meet.Coefficient.feedback (table q hq V) (kernel hK) G F =
      (∫ e, X e * Y e ∂μ) - ∫ e, (μ[X | Z]) e * Y e ∂μ := by
  intro V hK μ X Y Z
  let P := table q hq V
  let C := kernel hK
  let u (y : Word A s) := (P.posterior C y).mean F
  have hcond := conditional hc hq s F
  change μ[X | Z] = (fun e => u (word s Prod.snd e)) at hcond
  change Meet.Coefficient.feedback P C G F = _
  rw [Variation.covariance, hcond]
  have h₁ : (∫ e, X e * Y e ∂μ) = P.mean (fun x => F x * G x) :=
    (joint_mean hc hq s (fun x _ => F x * G x)).trans
      (congrArg P.mean (funext fun x => (C x).mean_const (F x * G x)))
  have h₂ : (∫ e, u (word s Prod.snd e) * Y e ∂μ) =
      P.mean (fun x => (C x).mean u * G x) :=
    (joint_mean hc hq s (fun x y => u y * G x)).trans
      (congrArg P.mean (funext fun x => (C x).mean_mul_const u (G x)))
  rw [h₁, h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior
end
