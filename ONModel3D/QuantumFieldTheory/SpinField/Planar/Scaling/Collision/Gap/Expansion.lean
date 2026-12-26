module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Expansion.Site

/-! Each surviving monomial contains each of the four sampled slots
exactly once. Separate the sums before identifying the two copies of
the first window. The marked site itself is fixed throughout. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap

open NonGaussian
open Collision.Ring (Stack)
open Replica.Free (Dose)
open Cloud (atom table table_sample sample sum_atom sum_add_fun sum_sub_fun sum_const_mul sum_mul)

private theorem gain_eq (ν : State) (z : UnitFn) (n : ℕ) (X V Y W : Dose) :
    gain ν z n X V Y W =
      2 * edge ν z n X W * (table ν z n [X,W] [V,Y]).re -
      ((table ν z n [X,X] [V,W]).re * edge ν z n W Y +
        (table ν z n [X,X] [Y,W]).re * edge ν z n W V) := by
  unfold gain deficit
  ring

variable {ν : State} (hν : IsFreeBoundaryState betaChi ν)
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap
