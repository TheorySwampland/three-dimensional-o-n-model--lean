module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Update.EntryFlow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.ZeroDensity

/-! The initial numerator equals the base conditional and its total is the true exterior partition series. -/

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

variable {ι : Type} [DecidableEq ι] {m : ℕ} {B : Channel (width m) A}
    {hB : B.push q = q} {e : Estimates hB} {hh : Homogeneous q}
    {T : Series ι (regular hB) → (ι →₀ ℕ) → Module.End ℝ (regular hB)}
    {h : Series ι (regular hB)} {h₀ : Series.term 0 h = 0} {i : Site}

open Meet.Restart.Layer (block gradient)
open Letter.Center (Radial)

theorem numerator_origin (hz : Series.term 0 h = 0) (x : ↥({i} : Finset Site) → A)
    (d : ι →₀ ℕ) :
    numeratorRow e hh T h hz i x 0 d =
      if d = 0 then numeratorLetter e i x ⟨_,regular_one e⟩ else 0 := by
  have hf : (pathEntry e hh T h hz i 0).operator = 1 := by
    have hr : pathPotential e hh T h i 0 = 0 := by
      funext c
      rw [pathPotential,path_begin,map_zero,map_zero]
      rfl
    unfold pathEntry
    have he : ∀ {G : (ι →₀ ℕ) → regular hB} (hg : G 0 = 0), G = 0 →
        (boltzmann e G hg).operator = 1 := by
      rintro _ _ rfl
      exact boltzmann_zero e
    exact he _ hr
  rw [numeratorRow,flat_entry e hf]
  split <;> simp

theorem numerator_sum (hz : Series.term 0 h = 0) (t : ℝ) (d : ι →₀ ℕ) :
    ∑ x, numeratorRow e hh T h hz i x t d =
      eliminate e i ((pathEntry e hh T h hz i t).entry d) :=
  numerator_total e i _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
