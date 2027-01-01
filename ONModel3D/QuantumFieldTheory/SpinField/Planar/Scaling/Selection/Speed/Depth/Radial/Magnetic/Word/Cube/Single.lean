module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cube.Effective

/-! A single impulse or prediction error is tested at its own
center. The cost constant is the same as for the mixed words. -/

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

theorem Cost.single (h : Cost ν C) (hp : MeasurePreserving π μ ν.toMeasure)
    (hc : Clear s x) (i : I) (hf : Good (s i) (F i) B) :
    Second μ (shifted x F i ∘ π) (C*B) := by
  have he : Clear (fun _ : Unit => s i) (fun _ => x i) :=
    ⟨fun _ => hc.pos i,fun _ _ he => (he (Subsingleton.elim ..)).elim⟩
  have hh := liftSecond hp (h (F := fun _ => F i) he (fun _ => hf) {()})
  simp only [Function.comp_def,Meet.Marker.word,prod_singleton,card_singleton,pow_one] at hh
  exact hh

theorem Cost.difference (h : Cost ν C) (hp : MeasurePreserving π μ ν.toMeasure)
    (hc : Clear s x) (i : I) (hf : Good (s i) (F i - G i) B) :
    Second μ ((shifted x F i ∘ π) - shifted x G i ∘ π) (C*B) :=
  h.single (F := F-G) hp hc i hf

theorem Cost.word (h : Cost ν C) (hp : MeasurePreserving π μ ν.toMeasure)
    (hc : Clear s x) (hf : ∀ i, Good (s i) (F i) B) (t : Finset I) :
    Second μ (Meet.Marker.word t (fun i => shifted x F i ∘ π)) ((C*B)^t.card) :=
  liftSecond hp (h hc hf t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cube
end
