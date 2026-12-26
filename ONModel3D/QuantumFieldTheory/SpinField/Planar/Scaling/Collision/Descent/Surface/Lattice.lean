module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Surface.Lattice.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Surface.Lattice.Mirror
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Surface.Parallel

/-! The two reflected lattice tables obey the neutral-group comparison
and the charged inequalities for any pair of nonnegative windows. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent

open NonGaussian
open Replica.Free (Dose)

theorem surface {ν : State} (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (n : ℕ)
    (i : Fin 3) (k : ℤ) {x h : Dose} (hx : 0 ≤ x) (hh : 0 ≤ h) :
    Surface (front ν z n i k x h) (back ν z n i k x h) where
  toParallel := parallel hν z n hx hh (mirror_nonneg i k hx) (mirror_nonneg i k hh)
  direct := side_result hν z n hx hh (mirror_nonneg i k hx) (mirror_nonneg i k hh)
  reverse := side_result hν z n hh hx (mirror_nonneg i k hx) (mirror_nonneg i k hh)
  mirror := front_mirror hν z n i k hx hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent
