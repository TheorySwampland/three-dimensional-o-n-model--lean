module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cube.Pair

/-! Recover the single error, every predicted subproduct and
every partial replacement from just the two one-leg probes. -/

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

theorem Cost.estimates [Fintype I] [DecidableEq I]
    (h : Cost ν C) (hp : MeasurePreserving π μ ν.toMeasure)
    (hc : Clear s x) (hη : 0 ≤ η) (hb : η ≤ B)
    (hf : ∀ i, Good (s i) (F i - G i) η) (hg : ∀ i, Good (s i) (G i) B) :
    (∀ i, Second μ ((shifted x F i ∘ π) - shifted x G i ∘ π) (C*η)) ∧
    (∀ S, Second μ (Meet.Marker.word S (fun i => shifted x F i ∘ π)) ((C*(2*B))^S.card)) ∧
    ∀ A, ∀ i ∉ A, Second μ
      (rest univ A i (fun j => shifted x F j ∘ π) (fun j => shifted x G j ∘ π))
      ((C*(2*B))^((univ : Finset I).erase i).card) := by
  have hu (i) := (hg i).change (U := F i) (hf i) hη hb
  have hv (i) := (hg i).enlarge (hη.trans hb) (show B ≤ 2*B by linarith)
  exact ⟨fun i => h.difference hp hc i (hf i),h.word hp hc hu,
    fun A i _ => h.mixed hp hc hu hv univ A i⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cube
end
