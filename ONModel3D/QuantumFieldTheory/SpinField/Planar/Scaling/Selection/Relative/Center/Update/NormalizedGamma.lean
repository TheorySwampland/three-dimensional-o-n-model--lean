module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Update.PathFlow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Update.PathGamma
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.LetterChange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.MissingOrigin

/-! Recover the true normalized root operator at the endpoint of the actual path. -/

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
open Letter Letter.Center
variable {U : (ι →₀ ℕ) → Module.End ℝ (regular hB)}

def rootCoordinate (hh : Homogeneous q)
    (T : Series ι (regular hB) → (ι →₀ ℕ) → Module.End ℝ (regular hB))
    (h : Series ι (regular hB)) :=
  lift (Center.average T h) (linear (block hB hh) h)

omit [Fintype ι] in
theorem rootCoordinate_origin (hh : Homogeneous q) (T) (hz : Series.term 0 h = 0) :
    Series.term 0 (rootCoordinate hh T h) = 0 := by
  rw [rootCoordinate,lift_initial,term_linear,hz,map_zero,map_zero]

theorem path_numerator_root (hz : Series.term 0 h = 0)
    (T : Series ι (regular hB) → (ι →₀ ℕ) → Module.End ℝ (regular hB))
    (k : Predicts (weight_box e h hz) (puncture i) U)
    (hr : ∀ x, numeratorRow e hh T h hz i x 1 =
      convolve (missingLetter e i x U) (∑ y, numeratorRow e hh T h hz i y 1)) :
    RootEquation (weight_root e (rootCoordinate hh T h) (rootCoordinate_origin hh T hz) hh i) i U := by
  intro x
  have he := read_numerator (pathEntry e hh T h hz i 1) i x (missingLetter e i x U)
    (k.outside (likelihood e i x)) ?_
  · rw [linear_embed]
    rw [linear_embed,path_gamma e hh hz] at he
    have hhg : ∀ {Z : Series ι (regular hB)} (hz' : Series.term 0 Z = 0),
        Z = rootCoordinate hh T h →
        weight_root e Z hz' hh i =
          weight_root e (rootCoordinate hh T h) (rootCoordinate_origin hh T hz) hh i := by
      rintro _ _ rfl
      rfl
    rw [hhg _ (path_end T h (block hB hh))] at he
    rw [he]
    apply Series.ext
    intro d
    rw [lift_embed,term_ofFn]
    rfl
  change numeratorRow e hh T h hz i x 1 = _
  rw [hr x]
  refine congrArg (convolve (missingLetter e i x U)) ?_
  funext d
  rw [Finset.sum_apply]
  exact numerator_sum hz _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
