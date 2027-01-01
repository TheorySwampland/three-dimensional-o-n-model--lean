module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cube.Moment

/-! Carry the one-cube bound through arbitrary choices of which
positions have already been changed and through the probability
space of private terminal records. -/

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
    {π : Ω → SpinConfiguration 2} {B : ℝ}

theorem liftSecond (hp : MeasurePreserving π μ ν.toMeasure) {U : Observable}
    (h : Second ν.toMeasure U B) : Second μ (U ∘ π) B := by
  refine ⟨h.1.comp_measurePreserving hp,?_⟩
  have he : (∫ σ, U σ ^ 2 ∂μ.map π) = ∫ ω, U (π ω)^2 ∂μ :=
    integral_map hp.aemeasurable (by rw [hp.map_eq]; exact h.1.integrable_sq.aestronglyMeasurable)
  rw [hp.map_eq] at he
  exact he.symm.trans_le h.2

theorem Cost.mixed [DecidableEq I] (h : Cost ν C)
    (hp : MeasurePreserving π μ ν.toMeasure) (hc : Clear s x)
    (hf : ∀ i, Good (s i) (F i) B) (hg : ∀ i, Good (s i) (G i) B)
    (t A : Finset I) (i : I) :
    Second μ (rest t A i (fun j => shifted x F j ∘ π) (fun j => shifted x G j ∘ π))
      ((C*B)^(t.erase i).card) := by
  have hm (j) : Good (s j) (mix A F G j) B := by
    by_cases hj : j ∈ A
    · rw [mix,ite_eq_left hj]
      exact hf j
    rw [mix,ite_eq_right hj]
    exact hg j
  have he : mix A (fun j => shifted x F j ∘ π) (fun j => shifted x G j ∘ π) =
      fun j => shifted x (mix A F G) j ∘ π := by
    funext j σ
    by_cases hj : j ∈ A <;> simp [mix,hj,shifted]
  unfold Meet.Marker.rest
  rw [he]
  exact liftSecond hp (h hc hm (t.erase i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cube
end
