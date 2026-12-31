module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Similarity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Mirror.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Positive.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Magnetic.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Ball.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Ball.Law

/-! Move an entire reflection experiment by one Euclidean isometry. The vacuum normalization, field and joint test are unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

open Letter.Packet.Field.Plane (above mirrorTest mirror_test_apply)
open Planar.Recovery.Smooth.Exterior.Ball (read factor same_record)
open Transformation.Similarity (test test_apply test_compact)
open Reference.Reflection (Positive FinitePositive)
open scoped ComplexConjugate

abbrev Upper := Planar.Recovery.Strong.Magnetic.Window above

def PositiveHalf (Q : FieldLaw 2) : Prop :=
  Positive Q (fun f : Upper => f.val) (fun f => mirrorTest f.val)

variable (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : U.transpose * U = 1) (b : Point 2)

def shiftTest : SpinTest 2 →L[ℝ] SpinTest 2 :=
  test U hU b ⟨1,one_pos⟩ 0

theorem shift_image (f : SpinTest 2) (x : Point 2) :
    shiftTest U hU b f (U.mulVec x + b) = f x := by
  simpa only [shiftTest,one_smul,Real.one_rpow] using test_apply U hU b ⟨1,one_pos⟩ 0 f x

variable (hc : ConformalLaw Q Δ)

include hc in
theorem shift_preserving :
    MeasurePreserving (fun ω : Field 2 => ω.comp (shiftTest U hU b)) Q.toMeasure Q.toMeasure := by
  let R := fun ω : Field 2 => ω.comp (shiftTest U hU b)
  have hm : Measurable R := ((shiftTest U hU b).precomp ℝ).continuous.measurable
  have hrec : Q.toMeasure.map (read Set.univ) = Q.toMeasure.map (read Set.univ ∘ R) := by
    let f (g : Planar.Recovery.Smooth.Exterior.Ball.Compact Set.univ) := g.val
    let g := fun x => shiftTest U hU b (f x)
    refine same_record (f := f) (g := g) ?_
    intro n d
    obtain ⟨z,hz,he⟩ := (hc n (f ∘ d) (fun i => (d i).property.1)).1 U b 1 hU one_pos
    have h : z = g ∘ d := by
      funext i
      apply SchwartzMap.ext
      intro y
      obtain ⟨x,hx⟩ := (ConstructiveQFT.Model.Ising3D.ScalingLimit.rotationPointEquiv
        U hU).surjective (y-b)
      change U.mulVec x = y-b at hx
      change z i y = shiftTest U hU b (f (d i)) y
      rw [← eq_sub_iff_add_eq.mp hx,shift_image]
      simpa only [one_smul,Real.one_rpow,Function.comp_apply] using he i x
    exact h ▸ hz
  refine ⟨hm,?_⟩
  suffices h : Q.map R = Q from congrArg ProbabilityMeasure.toMeasure h
  apply OrderedPhase.fieldLaw_ext_of_map_eval
  intro f
  have hf : Measurable[Planar.Recovery.Smooth.Exterior.information Set.univ]
      (fun ω : Field 2 => ω f) :=
    Planar.Recovery.Smooth.Exterior.evaluate fun _ hx => (hx trivial).elim
  obtain ⟨v,hv,he⟩ := factor hf
  have hu := Planar.Recovery.Smooth.Exterior.Ball.read_measurable Set.univ
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_map (continuous_eval_const f).measurable hm,
    he,Function.comp_assoc,← Measure.map_map hv (hu.comp hm),← Measure.map_map hv hu,hrec]

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
