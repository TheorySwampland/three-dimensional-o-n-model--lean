module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Update.RadialField
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Update.Velocity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.NumeratorRead
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.SiteLimit

/-! Use exterior-centered potential representatives at every stage of the radial evolution. -/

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

open Meet.Restart.Layer (block)
open Letter.Center (primitive_zero velocity)

def pathScore (e : Estimates hB) (hh : Homogeneous q)
    (T : Series ι (regular hB) → (ι →₀ ℕ) → Module.End ℝ (regular hB))
    (h : Series ι (regular hB)) (i : Site) (x : ↥({i} : Finset Site) → A) (t : ℝ) : Row ι hB :=
  fun d => atLetter e i x (Meet.Restart.Layer.gradient hh e i (drift T h (block hB hh) t d))

def pathPotential (e : Estimates hB) (hh : Homogeneous q)
    (T : Series ι (regular hB) → (ι →₀ ℕ) → Module.End ℝ (regular hB))
    (h : Series ι (regular hB)) (i : Site) (t : ℝ) (d : ι →₀ ℕ) :=
  Meet.Restart.Layer.gradient hh e i (Series.term d (pathUpdate T h (block hB hh) t))

def pathEntry (e : Estimates hB) (hh : Homogeneous q)
    (T : Series ι (regular hB) → (ι →₀ ℕ) → Module.End ℝ (regular hB))
    (h : Series ι (regular hB)) (h₀ : Series.term 0 h = 0) (i : Site) (t : ℝ) :=
  boltzmann e (pathPotential e hh T h i t)
    (by rw [pathPotential,path_origin h₀,map_zero])

def numeratorRow (e : Estimates hB) (hh : Homogeneous q)
    (T : Series ι (regular hB) → (ι →₀ ℕ) → Module.End ℝ (regular hB))
    (h : Series ι (regular hB)) (h₀ : Series.term 0 h = 0) (i : Site)
    (x : ↥({i} : Finset Site) → A) (t : ℝ) : Row ι hB :=
  fun d => numeratorLetter e i x ((pathEntry e hh T h h₀ i t).entry d)

omit [Fintype ι] in
theorem pathScore_zero (hz : Series.term 0 h = 0) (x : ↥({i} : Finset Site) → A) (t : ℝ) :
    pathScore e hh T h i x t 0 = 0 := by
  simp only [pathScore,drift_origin hz,map_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
