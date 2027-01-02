module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Matrix

/-! Re-evaluate a closed cut program along a formal path. The same path applies to every occurrence of a given slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Rebase

open Finset PowerSeries WordJet Profile
open Arm (Graded)
open scoped Classical

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {v : FormalMultilinearSeries ℝ ℝ X} {α β : Type}

theorem mean (hv : v 0 = 0) {p : Multiset α → X → Direction}
    (hp : ∀ w, Graded (p w)) (P : Cut.Program α β) :
    path v (fun x => P.mean C (fun w => p w x)) =
      P.mean C (fun w => path v (p w)) := by
  unfold Cut.Program.mean
  rw [path_sum hv (fun i _ => (Graded.constant (P.weight i)).mul (hp (P.free i)))]
  refine sum_congr rfl fun i _ => ?_
  rw [path_mul hv (Graded.constant _) (hp _),path_constant hv]

theorem finish (hv : v 0 = 0) {g : Cut.Slot α β → X → Direction}
    (hg : ∀ z, Graded (g z)) (P : Cut.Program α β) :
    path v (fun x => P.finish C (fun z => g z x)) =
      P.finish C (fun z => path v (g z)) := by
  have ht (i : P.I) := Graded.prod (s := univ) (fun j _ => hg (P.item i j))
  simp only [Cut.Program.finish_eq_sum]
  rw [path_sum hv (fun i _ => (Graded.constant (P.weight i)).mul (ht i))]
  refine sum_congr rfl fun i _ => ?_
  rw [path_mul hv (Graded.constant _) (ht i),path_constant hv,
    path_prod hv (fun j _ => hg (P.item i j))]

variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem gate (hv : v 0 = 0) {p : Multiset α → X → Direction}
    (hp : ∀ w, Graded (p w)) (W : Cut.Wall α β κ) (i j : κ) :
    path v (fun x => Arm.inverse (W.matrix C (fun w => p w x)) i j) =
      Arm.inverse (W.matrix C (fun w => path v (p w))) i j := by
  let A := fun x => W.matrix C (fun w => p w x)
  have ha (a c) : Graded (fun x => A x a c) :=
    Cut.Program.mean_graded hp ((W.outside a).mul (W.inside c))
  have he : Profile.matrix v A = W.matrix C (fun w => path v (p w)) :=
    Matrix.ext fun a c => mean hv hp ((W.outside a).mul (W.inside c))
  rw [← he]
  exact path_inverse hv ha i j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Rebase
end
