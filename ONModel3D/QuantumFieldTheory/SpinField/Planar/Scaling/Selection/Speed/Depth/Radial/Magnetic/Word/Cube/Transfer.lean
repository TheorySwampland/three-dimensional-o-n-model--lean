module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cube.Gibbs
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cube.Mixed

/-! The physical marginal of a survey may be enlarged by private
randomness. The predicted point product still integrates to its
original spin word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cube

open MeasureTheory NonGaussian Finset
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.WallGate.Door
open StatisticalMechanics (shift)
open scoped Topology Classical

variable {I : Type} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {s : I → ℕ} {x : I → Site} {F G : I → Observable} {H : Observable}
    {A C : ℝ} {i j : I}

open Meet.Marker (Second word mix rest)
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {π : Ω → SpinConfiguration 2} {B η : ℝ}

theorem Clear.original [DecidableEq I] (hc : Clear s x) (hf : Supported s F)
    (hν : IsFreeBoundaryState betaChi ν) (hp : MeasurePreserving π μ ν.toMeasure)
    (t : Finset I) :
    (∫ v, word t (fun i => shifted x (wall s F) i ∘ π) v ∂μ) =
      ∫ σ, word t (shifted x F) σ ∂ν.toMeasure := by
  have hu : Continuous (word t (shifted x (wall s F))) :=
    continuous_finsetProd t fun i _ =>
      ((hc.updated hf) i).1.comp (StatisticalMechanics.continuous_shift _)
  have he := integral_map hp.aemeasurable hu.measurable.aestronglyMeasurable
  rw [hp.map_eq] at he
  exact he.symm.trans (hc.gibbs hf hν t)

theorem Cost.correct [Fintype I] [DecidableEq I]
    (h : Cost ν C) (hp : MeasurePreserving π μ ν.toMeasure)
    (hc : Clear s x) (hη : 0 ≤ η) (hb : η ≤ B)
    {u : I → Ω → ℝ} (hu : u = fun i => shifted x F i ∘ π)
    (hf : ∀ i, Good (s i) (F i - wall s G i) η) (hg : ∀ i, Good (s i) (wall s G i) B) :
    let v := fun i => shifted x (wall s G) i ∘ π
    (∀ i, Second μ (u i - v i) (C*η)) ∧
    (∀ S, Second μ (Meet.Marker.word S u) ((C*(2*B))^S.card)) ∧
    ∀ A, ∀ i ∉ A, Second μ (rest univ A i u v)
      ((C*(2*B))^((univ : Finset I).erase i).card) := by
  rw [hu]
  exact h.estimates hp hc hη hb hf hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cube
end
