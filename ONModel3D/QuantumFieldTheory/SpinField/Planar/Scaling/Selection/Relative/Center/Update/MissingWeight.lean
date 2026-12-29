module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Update.LetterVelocity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Update.Normalize

/-! Recover the density ratio for all missing-letter tests by integration, without choosing a representative logarithm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open MvPowerSeries Reference.Action Reference.Action.Series
open Letter.Center Meet.Reading.Orbit.Insertion Meet.Reading.Orbit.Insertion.Variation
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {B : Channel (width m) A}
    {hB : B.push q = q} {e : Estimates hB} {hh : Homogeneous q}
    {T : Series ι (regular hB) → (ι →₀ ℕ) → Module.End ℝ (regular hB)}
    {h : Series ι (regular hB)} {h₀ : Series.term 0 h = 0} {i : Site}

open Letter Letter.Center
open Meet.Restart.Layer (block)
open Filter

variable {V : ℝ → (ι →₀ ℕ) → Module.End ℝ (regular hB)}

theorem missing_normalized (hh : Homogeneous q) (he : Screen e)
    (hT : ∀ s, Predicts (weight_box e (Center.scale s h) (Center.scale_zero s h₀))
      cubes.box (T (Center.scale s h)))
    (hU : ∀ s, Predicts (weight_box e (Center.scale s h) (Center.scale_zero s h₀))
      (puncture i) (V s))
    (x : ↥({i} : Finset Site) → A) (t : ℝ) :
    numeratorRow e hh T h h₀ i x t =
      convolve (missingLetter e i x (V t))
        (∑ y, numeratorRow e hh T h h₀ i y t) := by
  exact Center.normalized e (fun a s => missingLetter e i a (V s))
    (numeratorRow e hh T h h₀ i) (pathScore e hh T h i)
    (fun a d => radial_missing_letter (h₀ := h₀) hU a d)
    (fun a d => radial_numerator h₀ (radial_scale_test (h₀ := h₀) hT) a d)
    (fun s d => (hU s).letter_total d) (missing_base hU)
    (fun a s => pathScore_zero h₀ a s) (letter_speed (h₀ := h₀) hh he hT hU)
    (fun a s => velocity_numerator h₀ (radial_scale_test (h₀ := h₀) hT) a s) x t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
