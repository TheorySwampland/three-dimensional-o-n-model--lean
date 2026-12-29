module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.InverseLaw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Algebra.Definition

/-! Cross multiplication removes the exterior contribution of each covariance before the spatial sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open Meet.Reading.Orbit.Insertion Meet.Reading.Orbit.Insertion.Variation
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {m : ℕ} {B : Channel (width m) A} {hB : B.push q = q}
    {ι : Type} [Fintype ι] [DecidableEq ι] {e : Estimates hB} {w : ℕ → Density ι e}
    {T U : (ι →₀ ℕ) → Module.End ℝ (regular hB)} {i : Site}

theorem Predicts.at_covariance (h : Predicts w cubes.box T) (k : Predicts w (puncture i) U)
    (x : ↥({i} : Finset Site) → A) (f : regular hB) :
    covariance U (likelihood e i x) f =
      convolve (missingLetter e i x U) (filledAt e i x T f - fun d => U d f) := by
  rw [convolve_sub,h.returned k x f]
  funext d
  rw [covariance,likelihood,times_comm,times_pull,times_unit e]
  rfl

theorem Predicts.cross_covariance (h : Predicts w cubes.box T) (k : Predicts w (puncture i) U)
    (x y : ↥({i} : Finset Site) → A) (f : regular hB) :
    convolve (missingLetter e i y U) (covariance U (likelihood e i x) f) -
      convolve (missingLetter e i x U) (covariance U (likelihood e i y) f) =
    convolve (convolve (missingLetter e i x U) (missingLetter e i y U))
      (filledAt e i x T f - filledAt e i y T f) := by
  rw [h.at_covariance k,h.at_covariance k,← convolve_assoc e,← convolve_assoc e,
    convolve_comm (missingLetter e i y U),← convolve_sub,sub_sub_sub_cancel_right]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
