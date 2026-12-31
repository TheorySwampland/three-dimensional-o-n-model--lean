module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Joint

/-! Joint transport preserves every raw versus sine moment,
including the nonsingular square testing matrix. -/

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
open Planar.Recovery.Smooth.Exterior.Ball (values measurable_values)
open UniqueCFT.Kelvin (inv inv_inv inv_eq_zero inv_smooth)
variable {J : Type} {f g h : J → SpinTest 2}

def sequence (ε : ℝ) (L : List J) (X : J → ℝ) := (L.map fun j => sine ε (X j)).prod

theorem measurable_sequence (ε : ℝ) (L : List J) : Measurable (sequence ε L) := by
  induction L with
  | nil => exact measurable_const
  | cons j L ih =>
    have h : Measurable (fun X : J → ℝ => X j) := measurable_pi_apply j
    exact (h.mul (Real.continuous_sinc.measurable.comp (measurable_const.mul h))).mul ih

theorem sequence_values (ε : ℝ) (L : List J) (f : J → SpinTest 2) (ω : Field 2) :
    sequence ε L (values f ω) = word ε (L.map f) ω := by
  simp only [sequence,Reference.Observation.word,List.map_map,Function.comp_def,values]

variable {D : Set (Point 2)} {T : Point 2 → Point 2} {w : Point 2 → ℝ}

theorem Joint.moment_eq (a : Joint Q Δ f g D T w) (u v : List J) (ε : ℝ) :
    moment Q (u.map g) (v.map g) ε = moment Q (u.map f) (v.map f) ε := by
  let F := fun X => sequence 0 u X * sequence ε v X
  have h : Measurable F := (measurable_sequence 0 u).mul (measurable_sequence ε v)
  have he (k : J → SpinTest 2) :
      (∫ X, F X ∂Q.toMeasure.map (values k)) = moment Q (u.map k) (v.map k) ε := by
    rw [integral_map (measurable_values k).aemeasurable h.aestronglyMeasurable]
    simp only [F,moment,sequence_values]
  rw [← he g,← he f,a.law]

omit [Fintype I] in
theorem Joint.matrix_eq (a : Joint Q Δ f g D T w) (U V : I → List J) (ε : ℝ) :
    matrix Q (fun j => (U j).map g) (fun j => (V j).map g) ε =
      matrix Q (fun j => (U j).map f) (fun j => (V j).map f) ε := by
  ext i j
  exact a.moment_eq (U i) (V j) ε

theorem Joint.expense_eq [DecidableEq I] (a : Joint Q Δ f g D T w)
    (U V : I → List J) (ε C : ℝ) :
    matrix Q (fun j => (U j).map g) (fun j => (V j).map g) ε ∈
      Reference.Observation.region ε C (fun j => (V j).map g) ↔
    matrix Q (fun j => (U j).map f) (fun j => (V j).map f) ε ∈
      Reference.Observation.region ε C (fun j => (V j).map f) := by
  simp only [a.matrix_eq U V ε,Reference.Observation.region,expense,List.length_map]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
