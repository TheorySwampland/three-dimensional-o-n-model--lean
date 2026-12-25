module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold.Turn

/-! In the folded energy the two copies of every interior bond give
the unpinned interaction. Each bond meeting the mirror contributes
one center character and at most one cosine of a difference angle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram XY

variable {I E : Type} (F : Position.Fold I) (z : Sample I)

private def leg (i : I) : List I := if F.level i = 0 then [] else [F.rep i]

private def remainder (i j : I) : ℝ :=
  re (turn F z i / turn F z j) -
    if near F i ∧ near F j then 2 * re (z.1 i / z.1 j) * re (z.2 i / z.2 j) else 0

private theorem remainder_symm (i j : I) : remainder F z i j = remainder F z j i := by
  have h (x y : Circle) : re (x / y) = re (y / x) := by
    rw [← inv_div, Position.Fold.re_inv]
  rw [remainder, remainder, h (turn F z i), h (z.1 i), h (z.2 i)]
  simp only [and_comm]

private def localAngle (i : I) := if F.level i = 0 then (1 : Circle) else z.2 i

private theorem local_turn {i : I} (hi : F.level i ≤ 0) :
    turn F z i = z.1 i * localAngle F z i ∧
      turn F z (F.mirror i) = z.1 i / localAngle F z i := by
  rcases hi.eq_or_lt with h | h
  · simp [F.fixed i h, turn_fixed F z h, localAngle, h]
  · rw [localAngle, ite_eq_right h.ne]
    exact ⟨turn_near F z h, turn_mirror F z h⟩

private theorem average_near {i j : I} (hi : F.level i ≤ 0) (hj : F.level j ≤ 0) :
    (remainder F z i j + remainder F z (F.mirror i) (F.mirror j)) / 2 =
      if F.level i = 0 ∨ F.level j = 0 then
        re (z.1 (F.rep i) / z.1 (F.rep j)) * word (first 1 z) (leg F i ++ leg F j)
      else 0 := by
  have hm : ¬ near F (F.mirror i) := by rw [near, F.flip]; omega
  have hpair : re (turn F z i / turn F z j) +
      re (turn F z (F.mirror i) / turn F z (F.mirror j)) =
      2 * re (z.1 i / z.1 j) * re (localAngle F z i / localAngle F z j) := by
    obtain ⟨hi₁, hi₂⟩ := local_turn F z hi
    obtain ⟨hj₁, hj₂⟩ := local_turn F z hj
    rw [hi₁, hi₂, hj₁, hj₂, mul_div_mul_comm, div_div_div_comm, real_mul,
      real_div (z.1 i / z.1 j)]
    ring
  have hb : ¬ (near F (F.mirror i) ∧ near F (F.mirror j)) := fun h => hm h.1
  rw [remainder, remainder, ite_eq_right hb, sub_zero,
    sub_add_eq_add_sub, hpair]
  have hi' : F.level i < 0 ↔ F.level i ≠ 0 := by omega
  have hj' : F.level j < 0 ↔ F.level j ≠ 0 := by omega
  by_cases hi₀ : F.level i = 0 <;> by_cases hj₀ : F.level j = 0 <;>
    simp [localAngle, near, leg, Position.Fold.rep, word, first, hi₀, hj₀, hi.not_gt,
      hj.not_gt, hi', hj', Position.Fold.re_inv, show re 1 = 1 by simp [re]] <;> ring

private theorem average {i j : I} (h : F.commonSide i j) :
    (remainder F z i j + remainder F z (F.mirror i) (F.mirror j)) / 2 =
      if F.level i = 0 ∨ F.level j = 0 then
        re (z.1 (F.rep i) / z.1 (F.rep j)) * word (first 1 z) (leg F i ++ leg F j)
      else 0 := by
  rcases h with h | ⟨hi, hj⟩
  · exact average_near F z h.1 h.2
  have h' := average_near F z (i := F.mirror i) (j := F.mirror j)
    (by rw [F.flip]; omega) (by rw [F.flip]; omega)
  rw [add_comm]
  simpa only [F.involutive i, F.involutive j, leg, F.flip, neg_eq_zero,
    F.rep_mirror] using h'

/-- The wall exponential includes edges within the mirror, which have
an empty list of external legs. All its coefficients are nonnegative. -/
theorem wall_decomposition [Fintype I] [Fintype E] (F : Position.Fold I) (g : Graph I E)
    (hs : Symmetric F g) :
    ∃ (w : E → ℝ) (p : E → XY.Charge I) (l : E → List I),
      (∀ e, 0 ≤ w e) ∧ ∀ z : Sample I, angleWeight g.charge g.coupling 1 (turn F z) =
        Real.exp (energy (interior F g) z.1 (first 1 z) (second 1 z)) *
        Real.exp (∑ e, w e * (re (p e z.1) * word (first 1 z) (l e))) := by
  let w (e : E) := if F.level (g.left e) = 0 ∨ F.level (g.right e) = 0 then
    g.coupling e else 0
  let p (e : E) := evaluation (F.rep (g.left e)) / evaluation (F.rep (g.right e))
  let l (e : E) := leg F (g.left e) ++ leg F (g.right e)
  refine ⟨w, p, l, fun e => ite_nonneg (g.nonneg _) le_rfl, fun z => ?_⟩
  rw [Position.Fold.angleWeight_eq, ← Real.exp_add]
  apply congrArg Real.exp
  rw [← sub_eq_iff_eq_add']
  calc
    _ = ∑ e, g.coupling e * remainder F z (g.left e) (g.right e) := by
      rw [Position.Fold.energy, energy, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [interior, first, second, Pi.one_apply, one_mul, remainder,
        ← real_div]
      split <;> ring
    _ = _ := by
      have hr := hs.reflect (remainder F z) (remainder_symm F z)
      rw [← add_self_div_two (∑ e, g.coupling e * remainder F z (g.left e) (g.right e))]
      nth_rw 2 [← hr]
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← mul_add, mul_div_assoc, average F z (hs.side e)]
      unfold w
      split
      · rfl
      · rw [mul_zero, zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold
end
