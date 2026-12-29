module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Mixture.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Color.Half

/-! Control the mixed-pair remainder by the preceding
integral norm of a bounded signed direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Mixture

open MeasureTheory
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped ENNReal

variable {A : Type} [Fintype A] {μ : FieldLaw 2} {p : ℕ}
    {a : ℝ} {φ : Group3 →* Equiv.Perm A} {V : Field 2 → A → ℝ}

theorem variation_mem (hV : Tangent μ a φ V) (q : ℝ≥0∞) :
    MemLp (Variation V) q μ.toMeasure := by
  obtain ⟨C,hC⟩ := hV.bounded
  have hm : Measurable (Variation V) :=
    Finset.measurable_sum _ fun b _ => (hV.measurable b).abs
  refine MemLp.of_bound hm.aestronglyMeasurable C (.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (variation_nonneg V ω)]
  exact hC ω

theorem moment_eq (hp : 0 < p) (hV : Tangent μ a φ V) :
    B μ p V = lpNorm (Variation V) p μ.toMeasure ^ p :=
  Color.moment_eq hp (variation_nonneg V) (variation_mem hV p).aestronglyMeasurable

theorem root_eq (hp : 0 < p) (hV : Tangent μ a φ V) :
    R μ p V = lpNorm (Variation V) (ENNReal.ofReal ((p:ℝ)/2)) μ.toMeasure ^ p :=
  Color.root_eq hp (variation_nonneg V) (variation_mem hV p).aestronglyMeasurable

theorem lower (hp : 3 ≤ p) (hV : Tangent μ a φ V) :
    R μ p V ≤ lpNorm (Variation V) ↑(p-1:ℕ) μ.toMeasure ^ p :=
  Color.half_moment (by omega : 2 ≤ p) (variation_nonneg V) (variation_mem hV _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Mixture
end
