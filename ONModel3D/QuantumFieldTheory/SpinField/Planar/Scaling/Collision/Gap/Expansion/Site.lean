module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Expansion.Row
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Bound.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Stack.Push

/-! At zero dose each copy is neutral separately. With the positive
mark on the second copy, the first copy has at least one negative leg.
The two old positive labels therefore cannot both lie on the second. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Expansion

open NonGaussian
open Replica (tags)
open Collision.Ring (Stack)
open Cloud (site site_perm site_unbalanced)

variable {ν : State} (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (n : ℕ)
  (p q v y w : Site)

include hν

theorem empty_site :
    terms (Stack.empty.read ν z n) p q v y = 2 *
      (site ν z n [p] [v] * site ν z n [q] [y] + site ν z n [p] [y] * site ν z n [q] [v] -
        site ν z n [p,q] [v,y]) := by
  rw [terms_read]
  simp (disch := simp) [row, Stack.read_empty hν, tags, site_unbalanced hν]

private theorem pin_left :
    row (pin (Stack.empty.read ν z n) w) p q v y true false =
      site ν z n [p] [w] * site ν z n [q,w] [v,y] := by
  rw [site_perm ν z n (List.Perm.swap w q []) (List.Perm.refl [v,y])]
  simp (disch := simp) [row, pin, Stack.read_empty hν, tags, site_unbalanced hν]

private theorem pin_right :
    row (pin (Stack.empty.read ν z n) w) p q v y false true =
      site ν z n [q] [w] * site ν z n [p,w] [v,y] := by
  rw [site_perm ν z n (List.Perm.swap w p []) (List.Perm.refl [v,y])]
  simp (disch := simp) [row, pin, Stack.read_empty hν, tags, site_unbalanced hν]

private theorem pin_both :
    row (pin (Stack.empty.read ν z n) w) p q v y true true =
      site ν z n [p,q] [v,w] * site ν z n [w] [y] +
        site ν z n [p,q] [y,w] * site ν z n [w] [v] := by
  rw [site_perm ν z n (List.Perm.refl [p,q]) (List.Perm.swap w v []),
    site_perm ν z n (List.Perm.refl [p,q]) (List.Perm.swap w y [])]
  simp (disch := simp) [row, pin, Stack.read_empty hν, tags, site_unbalanced hν]

private theorem pin_none : row (pin (Stack.empty.read ν z n) w) p q v y false false = 0 := by
  simp (disch := simp) [row, pin, Stack.read_empty hν, tags, site_unbalanced hν]

theorem mark_site :
    terms (fun P N => Stack.empty.mark ν z n P N w) p q v y = 2 *
      (site ν z n [p] [w] * site ν z n [q,w] [v,y] +
        site ν z n [q] [w] * site ν z n [p,w] [v,y] -
        (site ν z n [p,q] [v,w] * site ν z n [w] [y] +
          site ν z n [p,q] [y,w] * site ν z n [w] [v])) := by
  rw [terms_marked, terms_eq, pin_left hν, pin_right hν, pin_both hν, pin_none hν, sub_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Expansion
