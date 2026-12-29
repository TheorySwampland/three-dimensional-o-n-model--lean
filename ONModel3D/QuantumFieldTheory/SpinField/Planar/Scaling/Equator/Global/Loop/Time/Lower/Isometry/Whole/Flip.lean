module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Definition
import Mathlib.Tactic.FinCases

/-! Two spatial involutions of the time-zero lattice and their extensions
to the full lattice. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Symmetry

open UniqueCFT.Entropy

inductive Flip
  | swap
  | reflect
  deriving DecidableEq

namespace Flip

def site : Flip → Sweep.Site ≃ Sweep.Site
  | .swap => Function.Involutive.toPerm (fun x : Sweep.Site => ![x 1,x 0]) (by
      intro x
      funext d
      fin_cases d <;> rfl)
  | .reflect => Function.Involutive.toPerm (fun x : Sweep.Site => ![x 0,-x 1]) (by
      intro x
      funext d
      fin_cases d
      · rfl
      · change -(-x 1) = x 1
        exact neg_neg _)

def lattice : Flip → Site ≃ Site
  | .swap => Function.Involutive.toPerm (fun x : Site => ![x 0,x 2,x 1]) (by
      intro x
      funext d
      fin_cases d <;> rfl)
  | .reflect => Function.Involutive.toPerm (fun x : Site => ![x 0,x 1,-x 2]) (by
      intro x
      funext d
      fin_cases d
      · rfl
      · rfl
      · change -(-x 2) = x 2
        exact neg_neg _)

theorem site_twice (f : Flip) (x : Sweep.Site) : f.site (f.site x) = x := by
  cases f
  · exact (site .swap).left_inv x
  · exact (site .reflect).left_inv x

theorem lattice_twice (f : Flip) (x : Site) : f.lattice (f.lattice x) = x := by
  cases f
  · exact (lattice .swap).left_inv x
  · exact (lattice .reflect).left_inv x

theorem place (f : Flip) (i : Sweep.Site) :
    f.lattice (Equator.Plane.place i) = Equator.Plane.place (f.site i) := by
  cases f <;> rfl

theorem lattice_time (f : Flip) (x : Site) : f.lattice x 0 = x 0 := by
  cases f <;> rfl

theorem lattice_shift (f : Flip) (m : ℤ) (x : Site) :
    f.lattice (Pi.single 0 m+x) = Pi.single 0 m+f.lattice x := by
  cases f
  · funext j
    fin_cases j
    · rfl
    · change (Pi.single 0 m : Site) 2+x 2 = (Pi.single 0 m : Site) 1+x 2
      simp
    · change (Pi.single 0 m : Site) 1+x 1 = (Pi.single 0 m : Site) 2+x 1
      simp
  · funext j
    fin_cases j
    · rfl
    · rfl
    · change -((Pi.single 0 m : Site) 2+x 2) = (Pi.single 0 m : Site) 2+ -x 2
      simp

end Flip
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Symmetry
end
