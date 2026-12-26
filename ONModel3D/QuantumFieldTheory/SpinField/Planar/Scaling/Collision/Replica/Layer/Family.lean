module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Family.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Total

/-! Removing any layer preserves the hypotheses needed for the next
step. The vacuum comparison only pays for interactions between the
layer being removed and the sum of the other selected layers. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Family

open Free (Dose Legs)
open NonGaussian

variable {K : Type} [Fintype K] {ν : State} {f : K → Dose} {a b : Site → ℝ}
    {u : K → ℝ} {S : Site → Site → Prop} {P N : Legs} {s t : Finset K} {j : K}
    (h : Family ν f a b u S)
include h

theorem scale_sub (hν : IsFreeBoundaryState betaChi ν) (s : Finset K) :
    Free.Scale ν (total f s) a b :=
  h.scale.of_le hν (total_mono h.pos (Finset.subset_univ s))

theorem active (hst : s ⊆ t) (x : Site) (hx : total f s x ≠ 0) : total f t x ≠ 0 := by
  obtain ⟨k,hk,hkx⟩ := (total_ne h.pos s x).mp hx
  exact (total_ne h.pos t x).mpr ⟨k,hst hk,hkx⟩

theorem sep_sub (s : Finset K) : Free.Separated ν (total f s) a b S :=
  h.sep.of_support (h.active (Finset.subset_univ s))

theorem allowed_mono (he : Chain.Allowed (total f t) S P N) (hst : s ⊆ t) :
    Chain.Allowed (total f s) S P N :=
  he.restrict (h.active hst)

theorem allowed_sub (he : Chain.Allowed (total f Finset.univ) S P N) (s : Finset K) :
    Chain.Allowed (total f s) S P N :=
  h.allowed_mono he (Finset.subset_univ s)

theorem schedule (hν : IsFreeBoundaryState betaChi ν) (hj : j ∉ s) :
    Free.Schedule ν (total f s) (f j) a b (∑ k ∈ s, u k) (u j) S := by
  classical
  have he : total f s + f j = total f (insert j s) := by rw [total_insert f hj, add_comm]
  refine ⟨?_, total_cost h.cost s, h.cost j, ?_, ?_, ?_⟩
  · rw [he]
    exact h.scale_sub hν _
  · rw [he]
    exact h.sep_sub _
  · intro x y hx hy
    obtain ⟨k,hk,hkx⟩ := (total_ne h.pos s x).mp hx
    exact h.apart k j (fun h => hj (h ▸ hk)) x y hkx hy
  · intro x y hx hy
    obtain ⟨k,hk,hky⟩ := (total_ne h.pos s y).mp hy
    exact h.apart j k (fun h => hj (h.symm ▸ hk)) x y hx hky

theorem vacuum_lower (hν : IsFreeBoundaryState betaChi ν) (s : Finset K) :
    vacuum ν f s ≤ Free.mass ν (total f s) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [vacuum_insert ν f hj, total_insert f hj]
    exact (mul_le_mul_of_nonneg_left ih (Free.mass_pos ν _).le).trans
      (Free.mass_mul_le hν _ _ (h.pos j) (total_nonneg h.pos s))

theorem vacuum_le (hν : IsFreeBoundaryState betaChi ν) (s : Finset K) :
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
    refine ((h.schedule hν hj).vacuum hν (total_nonneg h.pos s) (h.pos j)).trans ?_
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
