module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cube.Effective

/-! The signed word is unchanged when all point readings are
resampled at their own walls. The other representatives can be
left at either stage of the replacement. -/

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

abbrev wall (s : I → ℕ) (F : I → Observable) (i : I) :=
  Stress.Fixed.Construction.WallGate.Door.predict (s i) (F i)

def Supported (s : I → ℕ) (F : I → Observable) :=
  ∀ i, Continuous (F i) ∧ DependsOn (F i) (box (s i) : Set Site)

theorem Clear.updated (hc : Clear s x) (hf : Supported s F) : Supported s (wall s F) :=
  fun i => ⟨predict_continuous _ (hf i).1,predict_depends (hc.pos i) (hf i).1 (hf i).2⟩

theorem Clear.gibbs [DecidableEq I] (hc : Clear s x) (hf : Supported s F)
    (hν : IsFreeBoundaryState betaChi ν) (t : Finset I) :
    (∫ σ, word t (shifted x (wall s F)) σ ∂ν.toMeasure) =
      ∫ σ, word t (shifted x F) σ ∂ν.toMeasure := by
  let f := shifted x (wall s F)
  let g := shifted x F
  have hh : ∀ A ⊆ t, ∀ i ∈ t, i ∉ A →
      |(∫ σ, f i σ * rest t A i f g σ ∂ν.toMeasure) -
        ∫ σ, g i σ * rest t A i f g σ ∂ν.toMeasure| ≤ 0 := by
    intro A _ i _ _
    have ht : Far (s i) (x i) (rest t A i f g) := by
      refine Far.prod (f := mix A f g) (t := t.erase i) fun j hj => ?_
      refine hc.far (mem_erase.mp hj).1.symm ?_
      by_cases h : j ∈ A
      · rw [mix,ite_eq_left h]
        exact near_shift _ ((hc.updated hf) j).1 ((hc.updated hf) j).2
      rw [mix,ite_eq_right h]
      exact near_shift _ (hf j).1 (hf j).2
    exact (abs_nonpos_iff.mpr (sub_eq_zero.mpr
      (Stress.Fixed.Construction.WallGate.Door.replace hν (hc.pos i) (hf i).1 ht).symm))
  have he := Meet.Marker.compare_word hh
  rw [mul_zero] at he
  exact sub_eq_zero.mp (abs_nonpos_iff.mp he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cube
end
