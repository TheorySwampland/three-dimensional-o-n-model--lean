module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Rebase.Program
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Replace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Survey

/-! Apply the moving argument to short physical words first, then assemble every local matrix and the whole contact program. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Rebase

open Network Finset PowerSeries WordJet
open Flow.Mark (Book)
open Contact (probe fill code Words)
open Lag (replace)
open scoped Classical

variable {X κ : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ}
    {p : ℕ → ℕ → List Signal.Mark → X → Direction}
    {R : FormalMultilinearSeries ℝ X X}

def probeAt (b : Book κ) (p : ℕ → ℕ → List Signal.Mark → X → Direction)
    (s j : ℕ) (t : F.Tone) (R : FormalMultilinearSeries ℝ X X) (x : X) (w : Words t) :=
  replace R (fun y => probe b p s j t y w) x

omit [Fintype κ] [DecidableEq κ] in
theorem probe_zero (hp : ∀ s j w, Arm.Graded (p s j w)) (b : Book κ) (s j : ℕ)
    (t : F.Tone) (R : FormalMultilinearSeries ℝ X X) (x : X) (w : Words t) :
    coeff 0 (probeAt b p s j t R x w) = coeff 0 (probe b p s j t 0 w) := by
  rw [probeAt,Lag.replace_path]
  exact Profile.path_mass (hp s j (Contact.marks b t j w))

set_option maxHeartbeats 1300000 in
theorem short (hR : R 0 = 0) (hp : ∀ s j w, Arm.Graded (p s j w))
    (b : Book κ) (s j : ℕ) (t : F.Tone) (x : X) :
    replace R (Short.read b.unit b.base b.left b.right p s j t) x =
      (code b t).finish C (fill b t (probeAt b p s j t R x)) := by
  let v := R.compContinuousLinearMap ((ContinuousLinearMap.id ℝ ℝ).smulRight x)
  have hv : v 0 = 0 := Lag.line_zero hR x
  let g := fun z y => Short.slot b.unit b.base b.left b.right p s j t y z
  have hg (z) : Arm.Graded (g z) := Short.graded_slot b.unit b.base b.left b.right hp s j t z
  have hw (w : Words t) : Arm.Graded (fun y => probe b p s j t y w) :=
    hp s j (Contact.marks b t j w)
  have hz : probeAt b p s j t R x =
      fun w => Profile.path v (fun y => probe b p s j t y w) :=
    funext fun _ => Lag.replace_path ..
  have he : (fun z => Profile.path v (g z)) = fill b t (probeAt b p s j t R x) := by
    rw [hz]
    funext z
    simp only [g,Contact.fill_eq]
    rcases z with w | ⟨i,l,a,c⟩
    · rfl
    exact gate hv hw (Contact.wall b t i l) a c
  rw [Lag.replace_path,← he]
  exact finish hv hg (code b t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Rebase
end
