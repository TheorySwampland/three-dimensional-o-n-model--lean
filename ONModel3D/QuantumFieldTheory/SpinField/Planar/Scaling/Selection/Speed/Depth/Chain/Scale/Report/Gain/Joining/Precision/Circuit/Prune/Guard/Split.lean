module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Guard.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Guard.Layout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Retain the normalized overflow on the original inner sample. The exterior bound scales by the same discount as both terms of the split. -/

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

def gapOverflow (μ : FieldLaw 2) (x : Point 2) (r : Spacing) (M η a : ℝ)
    (Y : Field 2 → ℝ) : Field 2 → ℝ :=
  fun ω => overflow μ x r.val M (η/2) Y ω / a

theorem overflow_guard (hR : R (gapSpot ht x r)) (hη : 0 < η) (ha : 0 < a)
    (hn : 0 ≤ᵐ[μ.toMeasure] Y) (hm : value μ.toMeasure Y ≤ M) :
    Guard R μ ht η a ((gapRing x r).shell s) (gapOverflow μ x r M η a Y) :=
  ⟨x,r,overflow μ x r.val M (η/2) Y,hR,Set.Subset.rfl,overflow_measurable ..,
    fun ω => ⟨flag_nonneg _ _ ω,flag_upper _ _ ω⟩,
    overflow_rare x r.val hn hm (half_pos hη),ha,rfl⟩

theorem Markov.guard_split (hμ : Markov μ) (hsub : U ⊆ Metric.ball (Volume.center x) (r.val/2))
    (hr : r.val ≤ L) (hd : Disjoint (Metric.ball (Volume.center x) (2*L)) S)
    (hη : 0 < η) (ha : 0 < a) (hY : GuardTest μ U Y) (hH : GuardTest μ S H)
    (hM : 0 ≤ M) (d : ℝ) :
    value (discount μ.toMeasure d) (H*Y) ≤
      M/(η/2) * value (discount μ.toMeasure d) H +
      a * value (discount μ.toMeasure d) (H * gapOverflow μ x r M η a Y * Y) := by
  have hr₀ : 0 < r.val := r.property
  have h₀ := hμ.overflow_cut hr₀ (hY.inside hsub) hY.1.mem
    (hH.outside hd (by linarith only [hr,hr₀] : r.val ≤ 2*L)) hH.1.mem
    hH.2.1 hM (half_pos hη)
  have hv : value μ.toMeasure (H * overflow μ x r.val M (η/2) Y * Y) =
      a * value μ.toMeasure (H * gapOverflow μ x r M η a Y * Y) := by
    unfold Precision.Forest.value
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    simp only [Pi.mul_apply,gapOverflow]
    field_simp
  rw [hv] at h₀
  rw [discount_value,discount_value,discount_value]
  exact (mul_le_mul_of_nonneg_left h₀ (Real.exp_pos (-d)).le).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
