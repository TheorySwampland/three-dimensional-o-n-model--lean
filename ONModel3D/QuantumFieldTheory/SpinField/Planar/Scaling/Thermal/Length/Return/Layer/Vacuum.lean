module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layer.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Free.Mass

/-! Absolute values preserve each individual layer vacuum when
the sign is constant within that layer. The combined vacuum is
bounded below by the product of the individual vacua. -/

public section
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return (Active)

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer

open Free (Dose)
open NonGaussian

variable {K : Type} {ν : State} {f : K → Dose}

theorem vacuum_abs_active (hν : Active ν) (hf : Signed f) (s : Finset K) :
    vacuum ν |f| s = vacuum ν f s :=
  Finset.prod_congr rfl fun j _ => Thermal.Length.Return.Odd.Free.mass_abs_eq hν (hf j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Family

open Free (Dose Legs)
open NonGaussian

variable {K : Type} [Fintype K] {ν : State} {f : K → Dose} {a b : Site → ℝ}
    {u : K → ℝ} {S : Site → Site → Prop} {P N : Legs} {s t : Finset K} {j : K}
    (h : Family ν f a b u S)
include h

theorem vacuum_lower_active (hν : Active ν) (s : Finset K) :
    vacuum ν f s ≤ Free.mass ν (total f s) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [vacuum_insert ν f hj, total_insert f hj]
    exact (mul_le_mul_of_nonneg_left ih (Free.mass_pos ν _).le).trans
      (Thermal.Length.Return.Odd.Free.mass_mul_le hν _ _ (h.pos j) (total_nonneg h.pos s))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Family

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layer

alias vacuum_abs := Collision.Replica.Layer.vacuum_abs_active
alias Family.vacuum_lower := Collision.Replica.Layer.Family.vacuum_lower_active

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layer
