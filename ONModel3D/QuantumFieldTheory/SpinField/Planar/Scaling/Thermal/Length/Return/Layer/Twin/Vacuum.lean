module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layer.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layer.Twin.Order
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Twin.Vacuum

/-! The cost of the two mirror copies on a common active free row
is bounded by the square of the original vacuum and the total cost. -/

public section
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return (Active)

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer

open NonGaussian
open Free (Dose edge mirrorDose mirrorDose_apply)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)

variable {ν : State}

variable {K : Type} [Fintype K] {i : Fin 3} {k : ℤ}
    {f : K → Dose} {A T η : ℝ} {B m : K → ℝ}

variable [LinearOrder K]

theorem Ordered.twin_mass_active (h : Ordered ν f A B m T η) (hν : Active ν)
    (ha : Across ν i k f A B) (j : K) :
    Free.mass ν (twin i k f j) ≤ Real.exp (4 * (2 * m j) ^ 2) * Free.mass ν (f j) ^ 2 := by
  let g : Bool → Dose := fun l => if l then mirrorDose i k (f j) else f j
  have ht : Layer.total g Finset.univ = twin i k f j := by
    rw [Layer.total, Fintype.sum_bool]
    rfl
  have hi : Function.Involutive (axisReflection i k) := fun _ => by simp [axisReflection]
  have row (x : Site) (hx : twin i k f j x ≠ 0) :
      ∑ y ∈ (f j).support, edge ν x y * f j y ≤ m j :=
    ((twin_ne_iff h.pos i k j x).mp hx).elim (h.across_row ha j x) (h.row j x)
  have apart (x y : Site) (hx : mirrorDose i k (f j) x ≠ 0) (hy : f j y ≠ 0) :
      edge ν x y ≤ A * B j / 4 := by
    rw [mirrorDose_apply] at hx
    simpa only [hi x] using ha.apart j j _ _ hx hy
  have H : Interior ν g (fun _ => A) (fun _ => B j) (fun _ => m j) := by
    refine pair_interior h.ha (h.hb j) (h.hm j) (h.small j) ?_ ?_ ?_ ?_ ?_
    · rintro (_ | _)
      · exact h.pos j
      intro x
      change 0 ≤ mirrorDose i k (f j) x
      rw [mirrorDose_apply]
      exact h.pos j _
    · rintro (_ | _)
      · exact h.total j
      simpa only [g, ite_true, mirror_sum] using h.total j
    · intro x hx l
      rw [ht] at hx
      cases l
      · exact row x hx
      change ∑ y ∈ (mirrorDose i k (f j)).support, edge ν x y * mirrorDose i k (f j) y ≤ m j
      rw [mirror_row_active hν]
      apply row
      rw [twin_apply, hi x, add_comm]
      rwa [twin_apply] at hx
    · intro l n hln x hx
      cases l <;> cases n <;> try contradiction
      · change mirrorDose i k (f j) x = 0
        rw [mirrorDose_apply]
        exact ha.disjoint j j x hx
      · change mirrorDose i k (f j) x ≠ 0 at hx
        rw [mirrorDose_apply] at hx
        exact by_contra fun hy => hx (ha.disjoint j j x hy)
    · intro l n hln x y hx hy
      cases l <;> cases n <;> try contradiction
      · rw [edge_comm_active hν]
        exact apart y x hy hx
      · exact apart x y hx hy
  have hv := (H.family_active hν le_rfl).vacuum_le_active hν Finset.univ
  rw [ht, Fintype.sum_bool, ← two_mul, vacuum, Fintype.prod_bool] at hv
  simpa only [g, ite_true, Bool.false_eq_true, ite_false, hν.mass_mirror, sq] using hv

theorem Ordered.twin_vacuum_active (h : Ordered ν |f| A B m T η) (hν : Active ν)
    (ha : Across ν i k |f| A B) (hf : Signed f) (s : Finset K) :
    vacuum ν (twin i k f) s ≤ Real.exp (4 * (2 * T) ^ 2) * vacuum ν f s ^ 2 := by
  rw [← vacuum_abs_active hν (hf.twin i k) s, twin_abs i k hf, ← vacuum_abs_active hν hf s]
  calc
    _ ≤ ∏ j ∈ s, Real.exp (4 * (2 * m j) ^ 2) * Free.mass ν (|f| j) ^ 2 :=
      Finset.prod_le_prod₀ (fun _ _ => (Free.mass_pos ν _).le) (fun j _ => h.twin_mass_active hν ha j)
    _ = Real.exp (∑ j ∈ s, 4 * (2 * m j) ^ 2) * vacuum ν |f| s ^ 2 := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow, Real.exp_sum, vacuum]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (dose_squares h.hm h.bound s))
      (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layer

alias Ordered.twin_mass := Collision.Replica.Layer.Ordered.twin_mass_active
alias Ordered.twin_vacuum := Collision.Replica.Layer.Ordered.twin_vacuum_active

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layer
