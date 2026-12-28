module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Operator

/-! The two assignments of each edge cost a factor of two. The
ordinary bridge factorial bound at twice the couplings therefore
controls all unfinished paths uniformly in the residual charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return

open Filter StatisticalMechanics Susceptibility.Average
open Current.Field.Trail (Weight Radius Column hold hold_mono hold_nonneg step step_apply step_sum full)
open scoped Topology

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (R : Rotor V E)

open NonGaussian.Bridge
open Current.Field.Trail (cut hold_cut cut_apply)

private def twice : NonGaussian.Bridge.Graph V E where
  left := R.base.left
  right := R.base.right
  coupling e := 2 * R.base.coupling e
  nonneg e := mul_nonneg zero_le_two (R.base.nonneg e)

omit [Fintype V] in
private theorem twice_jump (x y : V) : (twice R).jump x y = 2 * R.base.jump x y := by
  rw [Graph.jump,Graph.jump,Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  change (if R.base.tail d = x ∧ R.base.head d = y then 2 * R.base.coupling d.1 / 2 else 0) = _
  by_cases he : R.base.tail d = x ∧ R.base.head d = y
  · rw [ite_eq_left he,ite_eq_left he,PhaseDiagram.XY.Current.rate]; ring
  · rw [ite_eq_right he,ite_eq_right he,mul_zero]

private def major (C : ℝ) (n : ℕ) : Weight V :=
  cut ⟨_,continuous_tailBound (twice R) C n⟩

private theorem bound {C : ℝ} (hc : 0 ≤ C) {T : Table V}
    (ht : ∀ x A (q : Radius V), T x A q ≤ C) (n : ℕ) :
    ∀ x A, (move R ^ n) T x A ≤ major R C n := by
  induction n with
  | zero =>
    intro x A q
    change T x A q ≤ tailBound (twice R) C 0 q.val
    rw [tailBound_zero]
    exact ht x A q
  | succ n ih =>
    intro x A
    rw [pow_succ']
    change move R ((move R ^ n) T) x A ≤ _
    rw [move_apply]
    refine le_trans (b := ∑ y, R.base.jump x y • hold x (major R C n + major R C n))
      (Finset.sum_le_sum fun y _ => smul_le_smul_of_nonneg_left
        (hold_mono x (add_le_add (ih y _) (ih y _))) (R.base.jump_nonneg x y)) ?_
    intro q
    change (∑ y, R.base.jump x y • hold x (major R C n + major R C n)) q ≤ major R C (n+1) q
    have hh := tailBound_step (twice R) hc n q.property.1 x
    simp only [major,map_add,hold_cut,ContinuousMap.sum_apply,ContinuousMap.add_apply,
      ContinuousMap.smul_apply,smul_eq_mul,cut_apply,Transfer.hold_apply,ContinuousMap.coe_mk]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_)) hh
    rw [twice_jump]
    ring

theorem power_zero {C : ℝ} (hc : 0 ≤ C) {T : Table V}
    (ht : ∀ x A (q : Radius V), |T x A q| ≤ C) (x : V) (A : V → ℤ) (q : Radius V) :
    Tendsto (fun n : ℕ => (move R ^ n) T x A q) atTop (𝓝 0) := by
  have hu (y B r) : T y B r ≤ C := (le_abs_self _).trans (ht y B r)
  have hl (y B r) : (-T) y B r ≤ C := (neg_le_abs _).trans (ht y B r)
  refine squeeze_zero_norm (fun n => ?_) (tendsto_tailBound (twice R) C q.val)
  rw [Real.norm_eq_abs]
  refine abs_le'.mpr ⟨bound R hc hu n x A q,?_⟩
  have hb : (move R ^ n) (-T) x A q ≤ major R C n q := bound R hc hl n x A q
  rw [map_neg,Pi.neg_apply,Pi.neg_apply,ContinuousMap.neg_apply] at hb
  exact hb

/-- Identification of the positive path sum by a bounded solution
of its first-step recursion. -/
theorem sum_of_solution {C : ℝ} (hc : 0 ≤ C) {T : Table V}
    (ht : ∀ x A (q : Radius V), |T x A q| ≤ C) {i : V} {F : Family V}
    (hf : 0 ≤ F) (he : T = source i F + move R T) (x : V) (A : V → ℤ) (q : Radius V) :
    HasSum (fun n => term R i n x A q F) (T x A q) := by
  have hd : source i F = T - move R T := eq_sub_of_add_eq he.symm
  have hu (n : ℕ) : term R i n x A q F =
      (move R ^ n) T x A q - (move R ^ (n + 1)) T x A q := by
    change (move R ^ n) (source i F) x A q = _
    rw [hd,map_sub,pow_succ]
    rfl
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => term_nonneg R i n x A q hf)]
  simp only [hu,Finset.sum_range_sub']
  simpa only [sub_zero] using! (power_zero R hc ht x A q).const_sub (T x A q)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return
end
