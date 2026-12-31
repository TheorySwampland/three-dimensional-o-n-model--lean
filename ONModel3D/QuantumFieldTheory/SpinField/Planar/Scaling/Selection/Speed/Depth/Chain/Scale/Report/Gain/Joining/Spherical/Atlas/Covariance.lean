module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Observation.Readout

/-! Similarities of the physical chart preserve the entire field
law. In particular one calibration matrix works at every depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open scoped RealInnerProductSpace Topology Classical

open MeasureTheory Reference.Observation
open Letter.Packet.Field.Plane (above mirrorField mirrorTest mirror_apply mirror_twice)
open Planar.Recovery.Strong.Magnetic (info evaluate)
open NonGaussian.Pairing (IntegrableWords)
open Critical QFTInfra.Foundation Stress
open Transformation.Similarity (test test_apply test_compact eq_test)
open Planar.Recovery.Smooth.Exterior.Ball (read factor same_record)
variable {Δ : ℝ} {I : Type} [Fintype I] {Q : FieldLaw 2}

def move (Δ : ℝ) (r : Spacing) (b : Point 2) : SpinTest 2 →L[ℝ] SpinTest 2 :=
  test 1 (by simp) b r Δ

theorem move_apply (Δ : ℝ) (r : Spacing) (b : Point 2) (f : SpinTest 2) (x : Point 2) :
    move Δ r b f (r.val • x + b) = r.val ^ (Δ-3) • f x := by
  simpa only [move, Matrix.one_mulVec] using test_apply 1 (by simp) b r Δ f x

theorem move_law (hc : ConformalLaw Q Δ) (r : Spacing) (b : Point 2) :
    MeasurePreserving (fun ω : Field 2 => ω.comp (move Δ r b)) Q.toMeasure Q.toMeasure := by
  let R := fun ω : Field 2 => ω.comp (move Δ r b)
  have hm : Measurable R := ((move Δ r b).precomp ℝ).continuous.measurable
  have hrec : Q.toMeasure.map (read Set.univ) = Q.toMeasure.map (read Set.univ ∘ R) := by
    let f (g : Planar.Recovery.Smooth.Exterior.Ball.Compact Set.univ) := g.val
    let g := fun x => move Δ r b (f x)
    refine same_record (f := f) (g := g) ?_
    intro n d
    obtain ⟨z,hz,he⟩ := (hc n (f ∘ d) (fun i => (d i).property.1)).1 1 b r.val (by simp) r.property
    have h : z = g ∘ d := by
      funext i
      exact eq_test 1 (by simp) b r (he i)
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

omit [Fintype I] in
theorem move_matrix (hc : ConformalLaw Q Δ) (r : Spacing) (b : Point 2)
    (u v : I → List (SpinTest 2)) (ε : ℝ) :
    matrix Q (fun i => (u i).map (move Δ r b)) (fun i => (v i).map (move Δ r b)) ε =
      matrix Q u v ε := by
  have h := move_law hc r b
  ext i j
  have ht := integral_map h.measurable.aemeasurable
    (((continuous_word 0 (u i)).mul (continuous_word ε (v j))).measurable.aestronglyMeasurable
      (μ := Q.toMeasure.map (fun ω : Field 2 => ω.comp (move Δ r b))))
  rw [h.map_eq] at ht
  simpa only [matrix,moment,Pi.mul_apply,Reference.Observation.word,List.map_map,Function.comp_def,ContinuousLinearMap.comp_apply]
    using ht.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
