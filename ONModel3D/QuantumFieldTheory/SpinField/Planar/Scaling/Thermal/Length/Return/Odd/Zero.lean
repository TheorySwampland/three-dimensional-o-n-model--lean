module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Charge.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Stack.Push
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Expand
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Sample

import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal.Assign.Basic

/-! At zero vertical field the replicas separate for each
temperature. A packet of unequal lengths vanishes before taking
any limit in the mesh or the temperature. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd

open Collision Collision.Replica
open Replica.Free (Dose Legs physical physical_re tilt_zero integral_product)
open Collision.Ring (Stack scaled spinUnit)

variable {ν : State}

theorem physical_zero (hν : Active ν) (P N : Legs) :
    physical ν 0 P N = (siteMoment ν (tags true P) (tags true N)).re *
      (siteMoment ν (tags false P) (tags false N)).re := by
  rw [physical_re]
  simp only [tilt_zero,Complex.ofReal_one,mul_one,integral_product]
  exact (congrArg Complex.re (congrArg₂ (· * ·)
    (hν.siteMoment_real _ _) (hν.siteMoment_real _ _))).trans
      (by rw [← Complex.ofReal_mul,Complex.ofReal_re])

theorem read_empty (hν : Active ν) (z : UnitFn) (n : ℕ) (P N : Legs) :
    Stack.empty.read ν z n P N =
      Cloud.site ν z n (tags true P) (tags true N) *
        Cloud.site ν z n (tags false P) (tags false N) := by
  have hz : Layer.total (Stack.empty.field z n) Finset.univ = 0 := Fin.sum_univ_zero (Stack.empty.field z n)
  have hv : Layer.vacuum ν (Stack.empty.field z n) Finset.univ = 1 :=
    Fin.prod_univ_zero (fun j => Free.mass ν (Stack.empty.field z n j))
  rw [Stack.read,scaled,Layer.read,hz,hv,div_one,physical_zero hν,Cloud.site,Cloud.site]
  rw [mul_mul_mul_comm (spinUnit z n ^ _) _ (spinUnit z n ^ _),← pow_add,
    add_add_add_comm,Terminal.tags_length_add,Terminal.tags_length_add]

theorem table_zero (hν : Active ν) (z : UnitFn) (n : ℕ) {P N : List Dose}
    (h : P.length ≠ N.length) : (Cloud.table ν z n P N).re = 0 := by
  rw [Cloud.table_sample,← Cloud.sample_zero P]
  apply Cloud.sample_congr
  intro p hp
  rw [← Cloud.sample_zero N]
  apply Cloud.sample_congr
  intro q hq
  have he : p.length ≠ q.length := by rwa [hp.length_eq,hq.length_eq]
  rw [Cloud.site,hν.siteMoment_unbalanced he,Complex.zero_re,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd
