module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Free.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Upper
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Expansion
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Bound.Basic

/-! The first variation of the signed four-leg reading at one free
temperature. The physical square has a common vacuum factor and at
zero dose neutrality applies to each copy separately. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Gap

open Collision Collision.Replica
open Collision.Gap (terms test terms_physical sign gain deficit edge gain_eq test_linear test_sum)
open Collision.Ring (Stack Zone spinUnit spinUnit_pos)
open Replica.Free (Dose)
open Cloud (atom site site_perm table table_sample sample sum_atom sum_add_fun sum_sub_fun
  sum_const_mul sum_mul)

variable {ν : State} {X V Y : Dose}

theorem terms_nonneg (S : Stack) (hν : Active ν) (z : UnitFn)
    (n : ℕ) (p q v y : Site) : 0 ≤ terms (S.read ν z n) p q v y := by
  let w := Layer.total (S.field z n) Finset.univ
  have hh : 0 ≤ terms (Free.physical ν w) p q v y := by
    rw [terms_physical]
    exact Return.Odd.Free.observed_nonneg hν w _ _
  have hc := div_nonneg (pow_nonneg (spinUnit_pos z n).le 4)
    (Layer.vacuum_pos ν (S.field z n) Finset.univ).le
  refine (mul_nonneg hc hh).trans_eq ?_
  simp only [terms, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  change _ = sign a b * (spinUnit z n ^ 4 *
    (Free.physical ν w [(a,p),(b,q)] [(c,v),(d,y)] / Layer.vacuum ν (S.field z n) Finset.univ))
  ring

theorem test_nonneg (S : Stack) (hν : Active ν) (z : UnitFn) (n : ℕ)
    (hx : 0 ≤ X) (hv : 0 ≤ V) (hy : 0 ≤ Y) : 0 ≤ test X V Y (S.read ν z n) :=
  Finset.sum_nonneg fun p _ => mul_nonneg (hx p)
    (Finset.sum_nonneg fun q _ => mul_nonneg (hx q)
      (Finset.sum_nonneg fun v _ => mul_nonneg (hv v)
        (Finset.sum_nonneg fun y _ => mul_nonneg (hy y) (terms_nonneg S hν z n p q v y))))

namespace Expansion

open Collision.Gap.Expansion (row pin terms_eq terms_marked terms_read)

private theorem site_unbalanced (hν : Active ν) (z : UnitFn) (n : ℕ)
    {P N : List Site} (hne : P.length ≠ N.length) : site ν z n P N = 0 := by
  rw [site, hν.siteMoment_unbalanced hne, Complex.zero_re, mul_zero]

variable (hν : Active ν) (z : UnitFn) (n : ℕ)
  (p q v y w : Site)

include hν

theorem empty_site :
    terms (Stack.empty.read ν z n) p q v y = 2 *
      (site ν z n [p] [v] * site ν z n [q] [y] + site ν z n [p] [y] * site ν z n [q] [v] -
        site ν z n [p,q] [v,y]) := by
  rw [terms_read]
  simp (disch := simp) [Collision.Gap.Expansion.row, Return.Odd.read_empty hν, tags, site_unbalanced hν]

private theorem pin_left :
    Collision.Gap.Expansion.row (pin (Stack.empty.read ν z n) w) p q v y true false =
      site ν z n [p] [w] * site ν z n [q,w] [v,y] := by
  rw [site_perm ν z n (List.Perm.swap w q []) (List.Perm.refl [v,y])]
  simp (disch := simp) [Collision.Gap.Expansion.row, pin, Return.Odd.read_empty hν, tags, site_unbalanced hν]

private theorem pin_right :
    Collision.Gap.Expansion.row (pin (Stack.empty.read ν z n) w) p q v y false true =
      site ν z n [q] [w] * site ν z n [p,w] [v,y] := by
  rw [site_perm ν z n (List.Perm.swap w p []) (List.Perm.refl [v,y])]
  simp (disch := simp) [Collision.Gap.Expansion.row, pin, Return.Odd.read_empty hν, tags, site_unbalanced hν]

private theorem pin_both :
    Collision.Gap.Expansion.row (pin (Stack.empty.read ν z n) w) p q v y true true =
      site ν z n [p,q] [v,w] * site ν z n [w] [y] +
        site ν z n [p,q] [y,w] * site ν z n [w] [v] := by
  rw [site_perm ν z n (List.Perm.refl [p,q]) (List.Perm.swap w v []),
    site_perm ν z n (List.Perm.refl [p,q]) (List.Perm.swap w y [])]
  simp (disch := simp) [Collision.Gap.Expansion.row, pin, Return.Odd.read_empty hν, tags, site_unbalanced hν]

private theorem pin_none : Collision.Gap.Expansion.row (pin (Stack.empty.read ν z n) w) p q v y false false = 0 := by
  simp (disch := simp) [Collision.Gap.Expansion.row, pin, Return.Odd.read_empty hν, tags, site_unbalanced hν]

theorem mark_site :
    terms (fun P N => Stack.empty.mark ν z n P N w) p q v y = 2 *
      (site ν z n [p] [w] * site ν z n [q,w] [v,y] +
        site ν z n [q] [w] * site ν z n [p,w] [v,y] -
        (site ν z n [p,q] [v,w] * site ν z n [w] [y] +
          site ν z n [p,q] [y,w] * site ν z n [w] [v])) := by
  rw [terms_marked, terms_eq, pin_left hν, pin_right hν, pin_both hν, pin_none hν, sub_zero]

end Expansion

section

variable (hν : Active ν)
  (z : UnitFn) (n : ℕ) (X V Y : Dose)

include hν

theorem test_empty :
    test X V Y (Stack.empty.read ν z n) = 2 * deficit ν z n X X V Y := by
  simp only [test, Expansion.empty_site hν, deficit, edge, table_sample, sample,
    sum_add_fun, sum_sub_fun, sum_const_mul, sum_mul]

theorem test_mark (w : Site) :
    test X V Y (fun P N => Stack.empty.mark ν z n P N w) = 2 * gain ν z n X V Y (atom w) := by
  simp only [test, Expansion.mark_site hν, gain_eq, edge, table_sample, sample, sum_atom,
    sum_add_fun, sum_sub_fun, sum_const_mul, sum_mul]
  ring

end

theorem test_variation (hν : Active ν) (z : UnitFn) (n : ℕ)
    (X V Y : Dose) (D : Zone) (t : ℝ) :
    test X V Y (fun P N => Stack.empty.read ν z n P N +
      -t * D.sum n (Stack.empty.mark ν z n P N)) =
      2 * (deficit ν z n X X V Y - t * D.sum n (fun w => gain ν z n X V Y (atom w))) := by
  rw [test_linear X V Y (Stack.empty.read ν z n)
    (fun P N => D.sum n (Stack.empty.mark ν z n P N)) (-t), test_empty hν,
    test_sum X V Y D n (Stack.empty.mark ν z n)]
  simp only [test_mark hν, Zone.sum_const_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Gap
