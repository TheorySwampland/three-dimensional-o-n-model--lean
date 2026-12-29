module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.AllMoment

/-! Select one limit for all finite posterior coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet

open Reference MeasureTheory NonGaussian Meet Meet.Reading Meet.Reading.Orbit
open Meet.Restart.Layer (advance)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open LocalTest (regular weight_box)
open Reference.Action (Series)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}

theorem select (ι : Type) [DecidableEq ι] (e : Estimates hk) (h : Insertion.Screen e)
    (hh : Homogeneous q) :
    ∃ T : Series ι (regular hk) → (ι →₀ ℕ) → Module.End ℝ (regular hk),
      Center.Test.Predicts e T ∧ ∀ x (hx : Series.term 0 x = 0),
      LocalTest.Predicts (weight_box e x hx) cubes.box (T x) := by
  have hu (x : Series ι (regular hk)) (hx : Series.term 0 x = 0) :
      ∃ U, LocalTest.Predicts (weight_box e x hx) cubes.box U := by
    obtain ⟨U,_,hU⟩ := h.approaches hh (h := fun d => Series.term d x) hx
    exact ⟨U,LocalTest.predicts_of_close hU⟩
  let T (x : Series ι (regular hk)) := if hx : Series.term 0 x = 0 then (hu x hx).choose else 0
  have hp (x) (hx : Series.term 0 x = 0) :
      LocalTest.Predicts (weight_box e x hx) cubes.box (T x) := by
    unfold T
    rw [dite_eq_left hx]
    exact (hu x hx).choose_spec
  exact ⟨T,fun x hx => (hp x hx).approaches,hp⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet
end
