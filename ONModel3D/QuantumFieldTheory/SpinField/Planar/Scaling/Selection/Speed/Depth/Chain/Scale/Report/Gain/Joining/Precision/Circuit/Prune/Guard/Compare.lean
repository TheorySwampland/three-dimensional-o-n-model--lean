module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Guard.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Band.Predict
import Mathlib.Tactic.Linarith

/-! An exterior field test can see the previous observable through the band prediction. This comparison uses the original conditional expectation before charging the common discount. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Finset Filter MeasureTheory
open Critical (Spacing)
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Letter.Packet.Field.Annulus (band within beyond)
open Recovery.Strong.Magnetic (info info_le info_mono)
open Chain.Scale.Report.Gain.Joining
open Network
open Precision.Forest (value)
open Shield.Raw.Gate (discount discount_value)
open Reference Recovery.Letter
open Real (exp)
open scoped Classical

variable {μ : FieldLaw 2} {U S T : Set Volume.Space} {X Y H : Field 2 → ℝ}
    {x : Point 2} {r : Spacing} {L M : ℝ}

variable {B : Type} [Fintype B] {V : Reader (B × Tag.Bits)}
    {δ t K s η a b d : ℝ} {ht : 100 ≤ s} {R : Spot → Prop} {A : Field 2 → ℝ}

theorem Markov.guard_compare (hμ : Markov μ) (hL : 0 < L)
    (hsub : U ⊆ Metric.ball (Volume.center x) (L/2))
    (hd : Disjoint (Metric.ball (Volume.center x) (2*L)) S)
    (hY : GuardTest μ U Y) (hX : Capped μ.toMeasure X) (hA : Capped μ.toMeasure A)
    (hH : GuardTest μ S H)
    (hstep : X ≤ᵐ[μ.toMeasure] A + μ.toMeasure[Y | info (band x L)]) (d : ℝ) :
    value (discount μ.toMeasure d) (H*X) ≤ value (discount μ.toMeasure d) (H*A) +
      value (discount μ.toMeasure d) (H*Y) := by
  rw [discount_value,discount_value,discount_value,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hm := sup_le (info_le (band x L)) (info_le (beyond x L))
  have h₀ : Measurable[info (band x L) ⊔ info (beyond x L)] H :=
    (hH.outside hd (by linarith only [hL] : L ≤ 2*L)).mono le_sup_right le_rfl
  have hp := Precision.Portion.barrier_of_conditional (hμ x L hL)
    (hY.inside hsub) hY.1.mem
  rw [pairs_barrier (n := info (band x L)) hm hp h₀ hY.1.mem hH.1.mem]
  have hi := (hH.1.mul (hY.1.conditional (info_le (band x L)))).integrable
  unfold Precision.Forest.value
  rw [← integral_add (hH.1.mul hA).integrable hi]
  refine integral_mono_ae (hH.1.mul hX).integrable ((hH.1.mul hA).integrable.add hi) ?_
  filter_upwards [hstep,hH.2.1] with ω hω hh
  simp only [Pi.mul_apply,← mul_add]
  exact mul_le_mul_of_nonneg_left hω hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
