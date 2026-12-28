module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Plane.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Surface.Parallel.Word
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Isolate.Perm

/-! Each permutation of the centers moves the associated nearby
labels along with them. The same permutation preserves the canonical
lattice reading before passing to the chosen tail. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Collision Filter QFTInfra.Foundation
open FirstZero.Return (Tail)
open FirstZero.Orbit (stage)

variable {U : Tail} {ν : Path} {z : UnitFn} {c : ℝ} {X Y X' Y' : List (Point 2)}

theorem spot_perm (U : Tail) (ν : Path) (z : UnitFn) (hp : X.Perm X') (hn : Y.Perm Y') :
    list U ν z X Y = list U ν z X' Y' := by
  unfold list kernel
  apply congrArg (limUnder (U.val : Filter ℕ))
  funext n
  rw [Cloud.canonical_site, Cloud.canonical_site]
  exact Cloud.site_perm (ν n) z n (hp.map _) (hn.map _)

theorem Readout.perm (hr : Readout U ν z X Y c) (hp : X.Perm X') (hn : Y.Perm Y') :
    Readout U ν z X' Y' c := by
  intro ε hε
  obtain ⟨r,hr',he⟩ := hr ε hε
  refine ⟨r,hr',fun P N hi hP hN => ?_⟩
  obtain ⟨Q,hq,hQ⟩ := hP.perm hp.symm
  obtain ⟨M,hm,hM⟩ := hN.perm hn.symm
  rw [spot_perm U ν z hq hm]
  exact he Q M ((hq.append hm).nodup_iff.mp hi) hQ hM

theorem Resolved.perm (hr : Resolved U ν z X Y) (hp : X.Perm X') (hn : Y.Perm Y') :
    Resolved U ν z X' Y' := by
  have he : joint U ν z X Y = joint U ν z X' Y' := by
    apply congrArg (limUnder (stage U : Filter Cloud.Stage))
    funext a
    exact congrArg Complex.re (Cloud.table_perm (ν a.2) z a.2
      (hp.map (fun x => Cloud.spot x a)) (hn.map (fun x => Cloud.spot x a)))
  rw [Resolved, ← he]
  exact Readout.perm hr hp hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
