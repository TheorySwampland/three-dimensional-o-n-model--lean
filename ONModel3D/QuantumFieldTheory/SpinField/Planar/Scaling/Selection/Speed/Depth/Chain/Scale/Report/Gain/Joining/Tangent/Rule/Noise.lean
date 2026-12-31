module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tangent.Rule.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tangent.Power
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Private sampling cost for a pair of field readers. Center the
integral on the dilated field; each translated child has precisely the
same mean-square discrepancy as the original pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Response

namespace Rule

open Critical MeasureTheory Filter Reference
open Recovery.Letter Recovery.Layer.Match
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

open Normalize (Slot)
open UniqueCFT.Report (Law)
open Draw (Stable variation)

open Selection.Letter.Packet.Field (Variation signed)
open Selection.Letter.Packet.Sensor (D)

variable {A B I J : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
    {μ : FieldLaw 2} {m : ℕ} {h b L : ℝ} {T : (J → ℝ) → Law B}

private theorem noise [DecidableEq I] (p q : I → Law A) (w : J → I → ℝ) (H : J → A → ℝ)
    (ht : ∀ a, Noise.Control (fun x => (T x).mass a) L)
    (hb : 0 ≤ b) (hw : ∀ j i, |w j i| ≤ b) (hH : ∀ j a, |H j a| ≤ 1) :
    let X := Noise.column w H
    variation (Noise.output p w H T) (Noise.output q w H T)^2 ≤
      2 * variation (T (Noise.expected p X)) (T (Noise.expected q X))^2 +
      Noise.fee B J I L b * ∑ i, variation (p i) (q i)^2 := by
  have hc := Noise.expected_sq p q (Noise.column w H) (Noise.column_le _ _ hb hw hH)
  intro X
  rw [Noise.fee,add_mul,mul_assoc (Noise.linear _ _ _ _),← add_assoc]
  exact (Noise.square p q w H ht hb hw hH).trans <|
    add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc
      (Noise.linear_nonneg _ _ _ (Noise.charge_nonneg _ _)))) le_rfl

theorem sample (hc : Stress.ConformalLaw μ h) (P Q : Reader A)
    (w : J → ↥(box m) → ℝ) (H : J → A → ℝ)
    (ht : ∀ a, Noise.Control (fun x => (T x).mass a) L)
    (hb : 0 ≤ b) (hw : ∀ j i, |w j i| ≤ b) (hH : ∀ j a, |H j a| ≤ 1)
    (hf : Noise.fee B J ↥(box m) L b * Fintype.card ↥(box m) ≤ 1/8) :
    let f (ω : Field 2) :=
      variation (T (Noise.expected (laws m P ω) (Noise.column w H)))
        (T (Noise.expected (laws m Q ω) (Noise.column w H))) ^ 2
    let E := ∫ ω, Variation (signed P Q) ω ^ 2 ∂μ.toMeasure
    Measurable f → Integrable f μ.toMeasure → (∫ ω, f ω ∂μ.toMeasure) ≤ E/16 →
    (∫ ω, variation (Noise.output (laws m P (D h m ω)) w H T)
      (Noise.output (laws m Q (D h m ω)) w H T) ^ 2 ∂μ.toMeasure) ≤ E/4 := by
  intro f E hm hi he
  let Y (i : ↥(box m)) (ω : Field 2) := variation (laws m P (D h m ω) i) (laws m Q (D h m ω) i)^2
  let a := Noise.fee B J ↥(box m) L b
  have hy (i : ↥(box m)) (_ : i ∈ Finset.univ) : Integrable (Y i) μ.toMeasure :=
    (Selection.Letter.Packet.Field.Mixture.preserving hc m i.val).integrable_comp_of_integrable
      (Block.square_integrable μ P Q)
  have hz (i : ↥(box m)) : (∫ ω, Y i ω ∂μ.toMeasure) = E := by
    have hmeas : Measurable (Variation (signed P Q)) :=
      Finset.measurable_sum _ fun r _ => ((P.measurable r).sub (Q.measurable r)).abs
    exact transport (Selection.Letter.Packet.Field.Mixture.preserving hc m i.val)
      (hmeas.pow_const 2)
  have hs := Selection.Letter.Packet.Sensor.preserving hc m
  have hu := hs.integrable_comp_of_integrable hi
  have hv := integrable_finsetSum _ hy
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((hu.const_mul 2).add (hv.const_mul a))
    (.of_forall fun ω => noise (laws m P (D h m ω)) (laws m Q (D h m ω)) w H ht hb hw hH)).trans ?_
  rw [integral_add' (hu.const_mul _) (hv.const_mul _),integral_const_mul,integral_const_mul,
    integral_finsetSum _ hy]
  simp only [hz,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Function.comp_apply]
  rw [transport hs hm,← mul_assoc a]
  have hE : 0 ≤ E := integral_nonneg fun _ => sq_nonneg _
  refine (add_le_add (mul_le_mul_of_nonneg_left he zero_le_two)
    (mul_le_mul_of_nonneg_right hf hE)).trans_eq ?_
  ring

end Rule

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Response
end
