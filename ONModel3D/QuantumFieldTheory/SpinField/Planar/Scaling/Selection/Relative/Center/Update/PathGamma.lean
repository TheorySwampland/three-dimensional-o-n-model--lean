module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Update.PathDensity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.GradientDensity

/-! The centered exterior projection in the drift leaves the genuine omitted-site density normalization intact. -/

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

open Meet.Restart.Layer (block gradient touch)

theorem path_gamma (e : Estimates hB) (hh : Homogeneous q) (hz : Series.term 0 h = 0)
    (i : Site) (t : ℝ) (z : Series ι (regular hB)) :
    lift ((pathEntry e hh T h hz i t).gamma i) z =
      lift ((weight_root e (pathUpdate T h (block hB hh) t) (path_origin hz _ t) hh i).gamma i) z := by
  let F := fun d => touch hB hh i (Series.term d (pathUpdate T h (block hB hh) t))
  let P := fun d => eliminate e i (F d)
  have hP : P 0 = 0 := by unfold P F; rw [path_origin hz,Meet.Restart.Layer.touch_zero,map_zero]
  have hQ : ∀ d, eliminate e i (P d) = P d := fun d => eliminate_idem _ _ _
  have hD : (F-P) 0 = 0 := by
    rw [Pi.sub_apply,hP,sub_zero]
    unfold F
    rw [path_origin hz,Meet.Restart.Layer.touch_zero]
  have he : (boltzmann e P hP).excludes i := by
    let R := fun (_ : ι →₀ ℕ) (f : Unit → regular hB) => eliminate e i (f ()) = f ()
    intro d
    exact boltzmann_induction e (fun _ : Unit => P) (fun _ => hP) R
      (Subtype.ext (condition_one i)) (fun _ => map_zero _)
      (fun _ _ _ hf hg => (map_add _ _ _).trans (congrArg₂ (· + ·) hf hg))
      (fun _ _ f g hf hg => fixed_times e i (f ()) hf (g ()) hg)
      (fun _ c _ hf => (map_smul _ _ _).trans (congrArg (c • ·) hf)) hQ d
  have hs := boltzmann_add e P (F-P) hP hD
  have ht : ∀ {u : (ι →₀ ℕ) → regular hB} (hu : u 0 = 0), u = F →
      (boltzmann e u hu).operator = (weight_root e (pathUpdate T h (block hB hh) t)
        (path_origin hz _ t) hh i).operator := by
    rintro _ _ rfl
    rfl
  exact (Density.canonical he ((ht _ ((add_comm P (F-P)).trans (sub_add_cancel F P))).symm.trans hs) z).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
