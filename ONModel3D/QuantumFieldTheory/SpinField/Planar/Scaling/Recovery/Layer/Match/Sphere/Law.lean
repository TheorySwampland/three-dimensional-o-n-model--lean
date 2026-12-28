module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Record

/-! The conformal identities on finite-dimensional distributions
give equality of the laws of arbitrary continuous readouts. No
moment bound is needed for the change of variables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere.Row

open MeasureTheory Critical QFTInfra.Foundation
open Stress (SameLaw ConformalLaw)
open Stress.Multiple.Expansion.Window (Block placeTest kelvin)

def block (X : Row) : Block :=
  let e := Fintype.equivFin X.index
  ⟨_,X.color ∘ e.symm,X.test ∘ e.symm⟩

def distribution (μ : FieldLaw 2) (X : Row) := μ.toMeasure.map X.apply

variable {μ : FieldLaw 2} {Δ : ℝ} {X Y : Row}

private theorem distribution_map (μ : FieldLaw 2) (X : Row) (g : RealTest → RealTest) :
    distribution μ (X.map g) =
      (μ.toMeasure.map (fun ω i => ω ((X.block.map g).tests i))).map
        (fun z => X.rule (z ∘ Fintype.equivFin X.index)) := by
  have hj : Measurable fun ω : Field 2 => fun i => ω ((X.block.map g).tests i) :=
    (continuous_pi fun _ => continuous_eval_const _).measurable
  have hk : Measurable (fun z : Fin (Fintype.card X.index) → ℝ =>
      X.rule (z ∘ Fintype.equivFin X.index)) :=
    (X.continuous.comp (continuous_pi fun i => _root_.continuous_apply (Fintype.equivFin X.index i))).measurable
  rw [Measure.map_map hk hj,distribution]
  refine congrArg (Measure.map · μ.toMeasure) ?_
  funext ω
  simp [map_apply,block,Block.map,Block.tests,Function.comp_def]

theorem distribution_of_same {g : RealTest → RealTest}
    (h : SameLaw μ X.block.tests (X.block.map g).tests) :
    X.distribution μ = (X.map g).distribution μ := by
  have he := distribution_map μ X id
  have hid : X.map id = X := rfl
  rw [hid] at he
  rw [he,distribution_map]
  exact congrArg (Measure.map (fun z => X.rule (z ∘ Fintype.equivFin X.index))) h

theorem distribution_move (hc : ConformalLaw μ Δ) (hx : X.compact)
    (s : Spacing) (p : Point 2) :
    X.distribution μ = (X.move Δ s p).distribution μ := by
  have hb : X.block.compact := fun _ => hx _
  exact distribution_of_same (g := placeTest Δ s p) (Block.place_law hc hb s p)

theorem distribution_invert (hc : ConformalLaw μ Δ) (hx : X.good) :
    X.distribution μ = (X.invert Δ).distribution μ := by
  have hb : X.block.good := fun _ => hx _
  exact distribution_of_same (g := kelvin Δ) (Block.invert_law hc hb)

theorem square_of_distribution (he : X.distribution μ = Y.distribution μ)
    (hx : X.square μ) : Y.square μ := by
  have hs (Z : Row) : Integrable (fun x : ℝ => x^2) (Z.distribution μ) ↔ Z.square μ :=
    integrable_map_measure (continuous_id.pow 2).aestronglyMeasurable
      Z.continuous_apply.measurable.aemeasurable
  exact (hs Y).mp (he ▸ (hs X).mpr hx)

theorem integral_of_distribution (he : X.distribution μ = Y.distribution μ) :
    (∫ ω, X.apply ω ∂μ.toMeasure) = ∫ ω, Y.apply ω ∂μ.toMeasure := by
  have hs (Z : Row) : (∫ x : ℝ, x ∂Z.distribution μ) = ∫ ω, Z.apply ω ∂μ.toMeasure :=
    integral_map Z.continuous_apply.measurable.aemeasurable continuous_id.aestronglyMeasurable
  rw [← hs X,he,hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere.Row
end
