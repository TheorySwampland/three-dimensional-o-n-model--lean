module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Move.Field

/-! # Translating the two sides of a pairing

Compact tests move with their full closed support. Pull an exterior
test back by the inverse translation before applying the centered
identity. The measurable equivalence gives the integral identity
without any regularity assumption on the two paired readings. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus

open Reference MeasureTheory QFTInfra.Foundation Stress
open Recovery.Strong.Magnetic (info)
open Critical.Interaction (radius)

variable {μ : FieldLaw 2} {Δ r : ℝ} {U V : Set (Point 2)}
    {X Y : Field 2 → ℝ} {x : Point 2}

theorem move_info (x : Point 2) (hu : ∀ y, y-x ∈ U → y ∈ V) :
    @Measurable (Field 2) (Field 2) (info V) (info U) (move x) := by
  unfold info
  apply measurable_comap_iff.mpr
  let _ : MeasurableSpace (Field 2) := info V
  refine Measurable.of_eval fun f => ?_
  exact Recovery.Strong.Magnetic.evaluate (f := SchwartzMap.compSubConstCLM ℝ x f.val)
    (f.property.1.comp_homeomorph (Homeomorph.subRight x))
    (fun y hy => hu y (f.property.2 (tsupport_comp_subset_preimage ⇑f.val
      (continuous_id.sub (continuous_const (y := x))) hy)))

theorem move_within (x : Point 2) (hx : Measurable[info (within 0 r)] X) :
    Measurable[info (within x r)] (X ∘ move x) :=
  hx.comp (move_info x fun _ hy => by simpa only [within,Set.mem_ofPred_eq,sub_zero] using hy)

theorem move_band (x : Point 2) (hx : Measurable[info (band 0 r)] X) :
    Measurable[info (band x r)] (X ∘ move x) :=
  hx.comp (move_info x fun _ hy => by simpa only [band,Set.mem_ofPred_eq,sub_zero] using hy)

theorem move_beyond (x : Point 2) (hx : Measurable[info (beyond 0 r)] X) :
    Measurable[info (beyond x r)] (X ∘ move x) :=
  hx.comp (move_info x fun _ hy => by simpa only [beyond,Set.mem_ofPred_eq,sub_zero] using hy)

theorem move_back (hx : Measurable[info (beyond x r)] X) :
    Measurable[info (beyond 0 r)] (X ∘ move (-x)) :=
  hx.comp (move_info (-x) fun _ hy => by
    simpa only [beyond,Set.mem_ofPred_eq,sub_neg_eq_add,add_sub_cancel_right,sub_zero] using hy)

theorem move_integral (hμ : ConformalLaw μ Δ) (x : Point 2) (F : Field 2 → ℝ) :
    (∫ ω, F (move x ω) ∂μ.toMeasure) = ∫ ω, F ω ∂μ.toMeasure :=
  (move_preserving hμ x).integral_comp (moveEquiv x).measurableEmbedding F

theorem move_pair (hμ : ConformalLaw μ Δ) (x : Point 2)
    (h : ∀ Z : Field 2 → ℝ, Measurable[info (beyond 0 r)] Z →
      (∃ B, ∀ ω, |Z ω| ≤ B) →
      (∫ ω, Y ω * Z ω ∂μ.toMeasure) = ∫ ω, X ω * Z ω ∂μ.toMeasure) :
    ∀ Z : Field 2 → ℝ, Measurable[info (beyond x r)] Z →
      (∃ B, ∀ ω, |Z ω| ≤ B) →
      (∫ ω, (Y ∘ move x) ω * Z ω ∂μ.toMeasure) =
        ∫ ω, (X ∘ move x) ω * Z ω ∂μ.toMeasure := by
  rintro Z hZ ⟨B,hB⟩
  have he := h (Z ∘ move (-x)) (move_back hZ) ⟨B,fun ω => hB _⟩
  rw [← move_integral hμ x (fun ω => Y ω * (Z ∘ move (-x)) ω),
    ← move_integral hμ x (fun ω => X ω * (Z ∘ move (-x)) ω)] at he
  simpa only [Function.comp_apply,move_add,neg_add_cancel,move_zero] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus
