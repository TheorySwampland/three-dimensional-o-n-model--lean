module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Symmetry.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Symmetry.Law

/-! Contract variation after averaging over the signed symmetries of a moving field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Symmetry

open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical (SignedLaw)
open Reference MeasureTheory Filter Stress Recovery.Smooth.Exterior
open Recovery.Letter.Restart.Symmetry (Group3 point_linear spin)
open Meet.Restart.Tagged.Omit (transform spatial internal)
open QFTInfra.Foundation
open scoped ENNReal Classical

variable {A : Type} [Fintype A] {μ : FieldLaw 2} {Δ a : ℝ}
    {V : Field 2 → A → ℝ} (φ : Group3 →* Equiv.Perm A)

private theorem mem (hi : ∀ b, Measurable[information (core a)] fun ω => V ω b)
    (hb : ∃ C, ∀ ω, Variation V ω ≤ C) (p : ℝ≥0∞) :
    MemLp (Variation V) p μ.toMeasure := by
  obtain ⟨C,hC⟩ := hb
  have hm : Measurable (Variation V) :=
    Finset.measurable_sum _ fun b _ => ((hi b).mono (information_le _) le_rfl).abs
  refine MemLp.of_bound hm.aestronglyMeasurable C (.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (variation_nonneg V ω)]
  exact hC ω

theorem signed_average_norm (hμ : ConformalLaw μ Δ) (ho : SignedLaw μ)
    (hi : ∀ b, Measurable[information (core a)] fun ω => V ω b)
    (hb : ∃ C, ∀ ω, Variation V ω ≤ C) {p : ℕ} (hp : 0 < p) :
    lpNorm (Variation (average φ V)) p μ.toMeasure ≤ lpNorm (Variation V) p μ.toMeasure :=
  norm_bound φ (ho.transform_ae hμ) (mem hi hb p) (by exact_mod_cast hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Symmetry
end
