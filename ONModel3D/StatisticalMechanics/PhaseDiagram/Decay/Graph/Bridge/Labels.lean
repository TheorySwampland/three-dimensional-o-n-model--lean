module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge.Several
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge.Level

/-! Designated bridges inside a planar table, traceaxis/active.md. The composition of the
chain operators is at most the table with the ends of the bridges added, and it is one of
the `k !` equal pairings when all negative ends lie in one window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge

open MeasureTheory
open scoped ENNReal NNReal
open QuantumFieldTheory.SpinField.NonGaussian
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
  (Reading Z act mix bare mix_apply act_mono act_scale measurable_Z)
open QuantumFieldTheory.SpinField.NonGaussian.Bridge
open Duration Duration.Cut
open MvPolynomial (X C pderiv)

variable {I E : Type} [Fintype I] [Fintype E] (g : Bridge.Graph I E)
  {q : I → ℝ} {k : ℕ} {f h : Fin k → I → ℝ} {W : I → ℝ}

omit [Fintype E] in
theorem tablet_cons (f h : I → ℝ) (P M : Multiset (I → ℝ)) :
    tablet (f ::ₘ P) (h ::ₘ M) = (∑ x, C (f x).toNNReal * X (Sum.inl x)) *
      (Cut.outer (fun x => (h x).toNNReal) * tablet P M) := by
  rw [tablet, tablet, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons]
  ring

omit [Fintype E] in
theorem tablet_add (P M P' M' : Multiset (I → ℝ)) :
    tablet (P + P') (M + M') = tablet P M * tablet P' M' := by
  rw [tablet, tablet, tablet, Multiset.map_add, Multiset.map_add, Multiset.prod_add,
    Multiset.prod_add]
  ring

omit [Fintype E] in
theorem tablet_zero : tablet (I := I) 0 0 = 1 := by simp [tablet]

omit [Fintype I] [Fintype E] in
/-- The ends of all bridges on one side. -/
def ends (f : Fin k → I → ℝ) : Multiset (I → ℝ) := (List.ofFn f : List (I → ℝ))

omit [Fintype I] [Fintype E] in
theorem ends_cons (f : Fin (k + 1) → I → ℝ) : ends f = f 0 ::ₘ ends (Fin.tail f) := by
  rw [ends, List.ofFn_succ]
  rfl

omit [Fintype I] [Fintype E] in
theorem ends_nonneg (hf : ∀ l, 0 ≤ f l) : ∀ p ∈ ends f, 0 ≤ p := fun p hp => by
  obtain ⟨l, rfl⟩ := (List.mem_ofFn' _ _).mp (Multiset.mem_coe.mp hp)
  exact hf l

omit [Fintype I] [Fintype E] in
theorem ends_const (W : I → ℝ) : ends (fun _ : Fin k => W) = Multiset.replicate k W := by
  rw [ends, List.ofFn_const, Multiset.coe_replicate]

variable [DecidableEq I]

theorem mix_value_le (f h : I → ℝ) (p : Cut.Poly I) (hq : 0 ≤ q) :
    act (mix g f h) (Duration.Cut.value g p) q ≤
      Duration.Cut.value g ((∑ x, C (f x).toNNReal * X (Sum.inl x)) *
        (Cut.outer (fun x => (h x).toNNReal) * p)) q := by
  have he : (∑ x, C (f x).toNNReal * X (Sum.inl x)) *
      (Cut.outer (fun x => (h x).toNNReal) * p) =
      ∑ a, C (f a).toNNReal * ∑ b, C (h b).toNNReal * (X (Sum.inl a) * (X (Sum.inr b) * p)) := by
    rw [outer_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_assoc, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun b _ => by ring)
  rw [he, value_sum, mix_apply]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [value_C, value_sum]
  refine mul_le_mul_right (Finset.sum_le_sum fun b _ => ?_) _
  rw [value_C]
  exact mul_le_mul_right (lower g hq a b p) _

/-- The bridges are one part of the table with their ends added. -/
theorem joint_value_le (k : ℕ) (f h : Fin k → I → ℝ) (p : Cut.Poly I) (hq : 0 ≤ q) :
    joint g k f h (Duration.Cut.value g p) q ≤
      Duration.Cut.value g (tablet (ends f) (ends h) * p) q := by
  induction k generalizing q with
  | zero => simp [joint, ends, tablet]
  | succ k ih =>
    refine (Chain.Marks.below _ hq fun r hr _ => ih _ _ hr).trans ((mix_value_le g _ _ _ hq).trans_eq ?_)
    rw [ends_cons, ends_cons, tablet_cons, mul_assoc, mul_assoc]

omit [DecidableEq I] in
theorem pderiv_window (f : I → ℝ) (b : I) :
    pderiv (Sum.inr b) (∑ x, C (f x).toNNReal * X (Sum.inl x) : Cut.Poly I) = 0 := by
  rw [map_sum]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X_of_ne (by simp), mul_zero]

omit [DecidableEq I] in
theorem pderiv_tablet (P : Multiset (I → ℝ)) (W : I → ℝ) (k : ℕ) (b : I) :
    pderiv (Sum.inr b) (tablet P (Multiset.replicate (k + 1) W)) =
      C (((k + 1 : ℕ) : ℝ≥0) * (W b).toNNReal) * tablet P (Multiset.replicate k W) := by
  have hP : pderiv (Sum.inr b)
      ((P.map fun f => ∑ x, C (f x).toNNReal * X (Sum.inl x)).prod : Cut.Poly I) = 0 := by
    induction P using Multiset.induction_on with
    | empty => simp
    | cons f P ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Derivation.leibniz, ih, pderiv_window, smul_zero,
        smul_zero, add_zero]
  rw [tablet, tablet, Multiset.map_replicate, Multiset.map_replicate, Multiset.prod_replicate,
    Multiset.prod_replicate, Derivation.leibniz, hP, smul_zero, add_zero, Derivation.leibniz_pow,
    pderiv_outer, Nat.add_sub_cancel, map_mul, map_natCast]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

/-- With all negative ends in one window every pairing gives the same bridges. -/
theorem value_joint (k : ℕ) (f : Fin k → I → ℝ) (W : I → ℝ) (hq : 0 ≤ q) :
    Duration.Cut.value g (tablet (ends f) (Multiset.replicate k W)) q =
      (k.factorial : ℝ≥0∞) * joint g k f (fun _ => W) (Z g) q := by
  induction k generalizing q with
  | zero => simp [joint, ends, tablet, value_one]
  | succ k ih =>
    let R : Cut.Poly I := tablet (ends (Fin.tail f)) (Multiset.replicate (k + 1) W)
    have he : tablet (ends f) (Multiset.replicate (k + 1) W) =
        ∑ a, C (f 0 a).toNNReal * (X (Sum.inl a) * R) := by
      rw [ends_cons, tablet, Multiset.map_cons, Multiset.prod_cons, mul_assoc, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => mul_assoc _ _ _
    have hm := measurable_joint g k (Fin.tail f) (fun _ => W) (measurable_Z g)
    have hs (b : I) (s : I → ℝ) (h₀ : 0 ≤ s) :
        Duration.Cut.value g (pderiv (Sum.inr b) R) s =
          ((((k + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (W b)) * (k.factorial : ℝ≥0∞)) *
            joint g k (Fin.tail f) (fun _ => W) (Z g) s := by
      rw [pderiv_tablet, value_C, ih _ h₀, mul_assoc _ (k.factorial : ℝ≥0∞)]
      push_cast
      rfl
    rw [he, value_sum]
    change _ = _ * act (mix g (f 0) W) (joint g k (Fin.tail f) (fun _ => W) (Z g)) q
    rw [mix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [value_C, pull g hq, mul_left_comm]
    refine congrArg (ENNReal.ofReal (f 0 a) * ·) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Chain.Marks.congr _ hq fun s h₀ _ => hs b s h₀, act_scale _ hm, Nat.factorial_succ]
    push_cast
    ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge
end
