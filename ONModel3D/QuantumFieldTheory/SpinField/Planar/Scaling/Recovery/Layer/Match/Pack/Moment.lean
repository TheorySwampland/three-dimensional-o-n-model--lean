module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Pack.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Ratio

/-! Conformal covariance transports the unit second moment to
each auxiliary window. This uses equality of the field laws on
one compactly supported test and allows a fixed global multiplier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Pack

open MeasureTheory Critical Critical.Interaction Scaling QFTInfra.Foundation
open Stress (SameLaw ConformalLaw)
open Stress.Multiple.Expansion.Window (Block placeTest)

def second (μ : FieldLaw 2) (f : RealTest) :=
  ∫ ω, (ω (componentTest 0 f)) ^ 2 ∂μ.toMeasure

variable {μ : FieldLaw 2} {Δ : ℝ} {f : RealTest}

private theorem second_eq {n : ℕ} {g h : Fin n → SpinTest 2}
    (he : SameLaw μ g h) (i : Fin n) :
    (∫ ω, (ω (g i)) ^ 2 ∂μ.toMeasure) = ∫ ω, (ω (h i)) ^ 2 ∂μ.toMeasure := by
  have hh (k : Fin n → SpinTest 2) :
      (∫ y, (y i)^2 ∂μ.toMeasure.map (fun ω j => ω (k j))) =
        ∫ ω, (ω (k i)) ^ 2 ∂μ.toMeasure :=
    integral_map (continuous_pi fun j => continuous_eval_const (k j)).measurable.aemeasurable
      (((continuous_apply i).pow 2).aestronglyMeasurable)
  rw [← hh g,← hh h,show μ.toMeasure.map (fun ω j => ω (g j)) = _ from he]

theorem second_place (hc : ConformalLaw μ Δ) (hf : HasCompactSupport ⇑f)
    (r : Spacing) (x : Point 2) :
    second μ (placeTest Δ r x f) = second μ f := by
  let a : Block := ⟨1,fun _ => 0,fun _ => f⟩
  have h : a.compact := fun _ => hf
  exact (second_eq (Block.place_law hc h r x) (0 : Fin 1)).symm

theorem auxiliary_second (hc : ConformalLaw μ Δ) (hf : HasCompactSupport ⇑f)
    (c : ℝ) (n : ℕ) (r : Spacing) (i : ↥(box n)) :
    second (μ.map (fun ω => c • ω)) (auxiliary n Δ r f i) =
      second (μ.map (fun ω => c • ω)) f := by
  simp only [second,second_map_smul]
  exact congrArg (c^2 * ·) (second_place hc hf r (grid n i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Pack
end
