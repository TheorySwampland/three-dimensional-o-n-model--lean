module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Transfer

/-! A common change of units for all letters. The two-site identity
uses the very same unshifted field before either reading is taken. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Radial


open Uniqueness.Rank.Radial.Wall.Read (gain)
open Critical Critical.Interaction MeasureTheory QFTInfra.Foundation Stress
open Equator.Rigid (normalizedLaw)
open Reference Recovery.Smooth.Exterior
open Stress.Fixed.Construction.Mesh.Root (embed)
open scoped Topology

variable {Q : FieldLaw 2} {Δ a : ℝ} {f : Field 2 → ℝ}


def lift (Q : FieldLaw 2) (c : Spacing) (i : Site) (f : Field 2 → ℝ) (ω : Field 2) :=
  f (((c.val / gain Q) • ω).comp (Reference.translate i))

theorem lift_measurable (Q : FieldLaw 2) (c : Spacing)
    (hf : Measurable[information (core a)] f) (i : Site) : Measurable (lift Q c i f) :=
  (hf.mono (information_le _) le_rfl).comp
    ((Meet.Restart.measurable_shift i).comp (continuous_const_smul _).measurable)

private theorem scaled_integral (c : Spacing) (hg : 0 < gain Q) {g : Field 2 → ℝ}
    (hm : Measurable g) :
    (∫ ω, g ((c.val / gain Q) • ω) ∂(normalizedLaw Q).toMeasure) =
      ∫ ω, g ω ∂(Q.map fun ω => c.val • ω).toMeasure := by
  have h : Measurable (fun ω : Field 2 => g ((c.val / gain Q) • ω)) :=
    hm.comp (continuous_const_smul _).measurable
  rw [← (Uniqueness.Rank.Radial.Wall.Read.preserves Q).map_eq,
    integral_map (continuous_const_smul _).measurable.aemeasurable h.aestronglyMeasurable,
    ProbabilityMeasure.toMeasure_map,
    integral_map (continuous_const_smul _).measurable.aemeasurable hm.aestronglyMeasurable]
  simp only [smul_smul,div_mul_cancel₀ _ hg.ne']

private theorem single_integral (c : Spacing) (hμ : ConformalLaw Q Δ) (hg : 0 < gain Q)
    {g : Field 2 → ℝ} (hm : Measurable g) (i : Site) :
    (∫ ω, lift Q c i g ω ∂(normalizedLaw Q).toMeasure) =
      ∫ ω, g ω ∂(Q.map fun ω => c.val • ω).toMeasure := by
  have hs := Meet.Restart.preserving hμ i
  refine (scaled_integral c hg (hm.comp hs.measurable)).trans ?_
  have h : Measurable (fun ω : Field 2 => g (c.val • ω)) :=
    hm.comp (continuous_const_smul _).measurable
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map (continuous_const_smul _).measurable.aemeasurable
      (hm.comp hs.measurable).aestronglyMeasurable,
    integral_map (continuous_const_smul _).measurable.aemeasurable hm.aestronglyMeasurable]
  have hw := integral_map hs.measurable.aemeasurable (h.aestronglyMeasurable (μ :=
    Q.toMeasure.map (Meet.Restart.shift i)))
  rw [hs.map_eq] at hw
  exact hw.symm

theorem integral_abs (c : Spacing) (hμ : ConformalLaw Q Δ) (hg : 0 < gain Q)
    (hf : Measurable[information (core a)] f) (i : Site) :
    (∫ ω, |lift Q c i f ω| ∂(normalizedLaw Q).toMeasure) =
      ∫ ω, |f ω| ∂(Q.map fun ω => c.val • ω).toMeasure :=
  single_integral c hμ hg (hf.mono (information_le _) le_rfl).abs i

theorem integral_sq (c : Spacing) (hμ : ConformalLaw Q Δ) (hg : 0 < gain Q)
    (hf : Measurable[information (core a)] f) (i : Site) :
    (∫ ω, lift Q c i f ω ^ 2 ∂(normalizedLaw Q).toMeasure) =
      ∫ ω, f ω ^ 2 ∂(Q.map fun ω => c.val • ω).toMeasure :=
  single_integral c hμ hg ((hf.mono (information_le _) le_rfl).pow_const 2) i

theorem integral_mul (c : Spacing) (hg : 0 < gain Q)
    (hf : Measurable[information (core a)] f) (i j : Site) :
    (∫ ω, lift Q c i f ω * lift Q c j f ω ∂(normalizedLaw Q).toMeasure) =
      ∫ ω, f (ω.comp (Reference.translate i)) * f (ω.comp (Reference.translate j))
        ∂(Q.map fun ω => c.val • ω).toMeasure := by
  have hm := hf.mono (information_le _) le_rfl
  exact scaled_integral c hg ((hm.comp (Meet.Restart.measurable_shift i)).mul
    (hm.comp (Meet.Restart.measurable_shift j)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Radial
end
