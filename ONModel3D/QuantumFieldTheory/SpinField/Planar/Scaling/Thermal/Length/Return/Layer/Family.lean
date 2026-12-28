module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layer.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Free.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Probe.Cost

/-! Removing one layer costs only its interactions with the remaining
layers. The total cost bounds every normalized subfamily vacuum. -/

public section
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return (Active)

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Family

open Free (Dose Legs)
open NonGaussian

variable {K : Type} [Fintype K] {ν : State} {f : K → Dose} {a b : Site → ℝ}
    {u : K → ℝ} {S : Site → Site → Prop} {P N : Legs} {s t : Finset K} {j : K}
    (h : Family ν f a b u S)
include h

theorem vacuum_le_active (hν : Active ν) (s : Finset K) :
    Free.mass ν (total f s) ≤ Real.exp (4 * (∑ k ∈ s, u k) ^ 2) * vacuum ν f s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    let U := ∑ k ∈ s, u k
    have hu : 0 ≤ U := (total_cost h.cost s).nonneg
    have he : 4 * u j * U + 4 * U ^ 2 ≤ 4 * (u j + U) ^ 2 := by
      linarith only [sq_nonneg (u j), mul_nonneg (h.cost j).nonneg hu]
    rw [total_insert f hj, add_comm (f j), vacuum_insert ν f hj, Finset.sum_insert hj]
    refine (Thermal.Length.Return.Odd.Free.Schedule.vacuum (h.schedule_active hν hj) hν (total_nonneg h.pos s) (h.pos j)).trans ?_
    calc
      _ ≤ Real.exp (4 * u j * U) * (Real.exp (4 * U ^ 2) * vacuum ν f s) *
          Free.mass ν (f j) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le)
          (Free.mass_pos ν _).le
      _ = Real.exp (4 * u j * U + 4 * U ^ 2) * (Free.mass ν (f j) * vacuum ν f s) := by
        rw [Real.exp_add]
        ac_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he)
        (mul_nonneg (Free.mass_pos ν _).le (vacuum_pos ν _ _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Family
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Ordered

open NonGaussian
open Free (Dose Legs)

variable {K : Type} [Fintype K] [LinearOrder K] {ν : State} {f : K → Dose}
    {A T η : ℝ} {B m : K → ℝ} {a b : Site → ℝ} {P N : Legs} (h : Ordered ν f A B m T η)

include h

theorem mass_le_active (hν : Active ν) (s : Finset K) :
    Free.mass ν (Layer.total f s) ≤ Real.exp (4 * cap T ^ 2) * vacuum ν f s := by
  have hf := (h.interior_active hν (a := 1) (b := 1) (fun _ => zero_lt_one)
    (fun _ => zero_lt_one)).family_active hν h.rate_le
  have h₀ : 0 ≤ ∑ j ∈ s, rate T m j := Finset.sum_nonneg fun j _ => h.rate_nonneg j
  have h₁ := (Finset.sum_le_sum_of_subset_of_nonneg (f := rate T m) (Finset.subset_univ s)
    fun j _ _ => h.rate_nonneg j).trans h.rate_le
  exact (hf.vacuum_le_active hν s).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ h₁ 2) (by norm_num)))
    (vacuum_pos ν f s).le)

theorem test_cost_active (hν : Active ν) (he : Access ν f A B a b P N)
    (s : Finset K) :
    Free.mass ν (Layer.total f s) * Probe.fee (P.length + N.length) *
      Probe.load
        (extend ν (Layer.total f Finset.univ) (upper f A m a) (lower f B m b) (cap T))
        (extend ν (Layer.total f Finset.univ) (lower f B m b) (upper f A m a) (cap T)) P N ≤
      testCost T P N a b * vacuum ν f s := by
  rw [h.test_load he, testCost]
  have hfee : 0 ≤ Probe.fee (P.length + N.length) := by unfold Probe.fee; positivity
  have hload := load_nonneg (fun i => (he.ha i).le) (fun i => (he.hb i).le) P N
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.mass_le_active hν s) hfee)
    (mul_nonneg (pow_nonneg (growth_pos h.cap_nonneg).le _) hload)).trans_eq (by ac_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Ordered

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layer

alias Family.vacuum_le := Collision.Replica.Layer.Family.vacuum_le_active
alias Ordered.mass_le := Collision.Replica.Layer.Ordered.mass_le_active
alias Ordered.test_cost := Collision.Replica.Layer.Ordered.test_cost_active

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layer
