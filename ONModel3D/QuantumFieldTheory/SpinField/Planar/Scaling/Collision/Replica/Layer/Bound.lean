module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Bound.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Family

/-! Divide by the individual vacua, including for layers of negative
sign. The comparison mass for the remaining layers is bounded before
each step, so the error of inserting one layer is quadratic in its cost. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Family

open NonGaussian
open Free (Dose Legs)

variable {K : Type} [Fintype K] {ν : State} {f : K → Dose} {a b : Site → ℝ}
    {u : K → ℝ} {U : ℝ} {S : Site → Site → Prop} {P N : Legs} {d : ℕ}

private theorem abs_mass_le (h : Family ν |f| a b u S) (hν : IsFreeBoundaryState betaChi ν)
    (hf : Signed f) (s : Finset K) :
    Free.mass ν |total f s| ≤ Real.exp (4 * (∑ i ∈ s, u i) ^ 2) * vacuum ν f s := by
  rw [total_abs f s h.disjoint, ← vacuum_abs hν hf s]
  exact h.vacuum_le hν s

private theorem sum_bounds (h : Family ν |f| a b u S) (hU : ∑ i, u i ≤ U) (s : Finset K) :
    0 ≤ ∑ i ∈ s, u i ∧ ∑ i ∈ s, u i ≤ U :=
  ⟨(total_cost h.cost s).nonneg, (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
    fun i _ _ => (h.cost i).nonneg).trans hU⟩

theorem read_le (h : Family ν |f| a b u S) (hν : IsFreeBoundaryState betaChi ν)
    (hf : Signed f) (hU : ∑ i, u i ≤ U) (he : Chain.Allowed (total |f| Finset.univ) S P N)
    (hp : P.length ≤ d) (s : Finset K) :
    |read ν f s P N| ≤ Real.exp (4 * U ^ 2) * (d.factorial : ℝ) * Probe.load a b P N := by
  have hs := h.scale_sub hν s
  have hd := h.sep_sub s
  have ha := h.allowed_sub he s
  rw [← total_abs f s h.disjoint] at hs hd ha
  have hl := load_nonneg (fun i => (h.scale.ha i).le) (fun i => (h.scale.hb i).le) P N
  have hv := vacuum_pos ν f s
  obtain ⟨h₀, h₁⟩ := h.sum_bounds hU s
  have hm : Free.mass ν |total f s| ≤ Real.exp (4 * U ^ 2) * vacuum ν f s := by
    refine (h.abs_mass_le hν hf s).trans ?_
    gcongr
  rw [read, abs_div, abs_of_pos hv, div_le_iff₀ hv]
  exact (hs.weighted hν hd ha).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul hm (Nat.cast_le.mpr (Nat.factorial_le hp)) (Nat.cast_nonneg _)
      (mul_nonneg (Real.exp_pos _).le hv.le)) hl).trans_eq (by ac_rfl))

theorem step [DecidableEq K] (h : Family ν |f| a b u S) (hν : IsFreeBoundaryState betaChi ν)
    (hf : Signed f) (hU : ∑ i, u i ≤ U) (he : Chain.Allowed (total |f| Finset.univ) S P N)
    (hp : P.length ≤ d) (hn : N.length ≤ d) {s : Finset K} {j : K} (hj : j ∉ s) :
    |read ν f (insert j s) P N - advance ν f s j P N| ≤
      charge d U * (u j)^2 * Probe.load a b P N := by
  have hs := h.schedule hν hj
  have ha := h.allowed_sub he (insert j s)
  rw [total_insert _ hj, add_comm] at ha
  rw [← total_abs f s h.disjoint, Pi.abs_apply] at hs ha
  have ht := hs.normalized hν (hf j) ha hp hn
  have hv := vacuum_pos ν f s
  have hl := load_nonneg (fun i => (h.scale.ha i).le) (fun i => (h.scale.hb i).le) P N
  obtain ⟨h₀, h₁⟩ := h.sum_bounds hU s
  have hu : u j ≤ U :=
    (Finset.single_le_sum (f := u) (fun i _ => (h.cost i).nonneg) (Finset.mem_univ j)).trans hU
  have hc := exp_loss_le d h₀ h₁ hu
  rw [read, advance, total_insert f hj, add_comm (f j), vacuum_insert ν f hj,
    div_mul_eq_div_div, ← sub_div, abs_div, abs_of_pos hv, div_le_iff₀ hv]
  refine ht.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (h.abs_mass_le hν hf s) (Chain.loss_nonneg d h₀ (u j))) hl).trans ?_)
  exact (le_of_eq (by ac_rfl)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hl) hv.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Family
