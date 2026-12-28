module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Integration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Tail

/-! The common path sum on a diagonal pair is the full partition
square minus the contribution of paths that visit the field vertex. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return

open StatisticalMechanics PhaseDiagram Susceptibility.Average
open NonGaussian.Bridge Sector
open Rotor (extend extend_nonneg extend_one extend_mono continuous_extend)
open Transfer (Reading)

variable {V E : Type} [Fintype V] [Fintype E] (R : Rotor V E)

open Current.Field.Trail (Weight Radius cut cut_apply full)
variable [DecidableEq V]

omit [DecidableEq V] in
theorem pair_bound (g : NonGaussian.Bridge.Graph V E) (A B : V → ℤ) (x i : V) {q : V → ℝ}
    (hq : q ≤ 1) : |pair g A B x i q| ≤ vacuum g 1 ^ 2 := by
  have hp : 0 ≤ base x i q := by unfold base; positivity
  have hu (y : V) : Real.sqrt (q y) ≤ 1 :=
    (Real.sqrt_le_sqrt (show q y ≤ 1 from hq y)).trans_eq Real.sqrt_one
  have hl : base x i q ≤ 1 := (mul_le_of_le_one_right (Real.sqrt_nonneg _) (hu _)).trans (hu _)
  have hv (P : V → ℤ) := (value_le g P q).trans (vacuum_mono g hq)
  unfold pair
  have h1 := value_nonneg g A q
  have h2 := value_nonneg g B q
  rw [abs_of_nonneg (by positivity),sq]
  exact (mul_le_of_le_one_left (mul_nonneg h1 h2) hl).trans
    (mul_le_mul (hv A) (hv B) h2 (vacuum_pos _ _).le)

theorem candidate_bound (i : V) (A : V → ℤ) (x : V) (Q : V → ℤ) (q : Radius V) :
    |candidate R i A x Q q| ≤ 2 * vacuum R.graph 1 ^ 2 := by
  have hu : extend q.val ≤ 1 := (extend_mono q.property.2).trans_eq extend_one
  change |difference R.graph none (some i) (complete (A+Q)) (some x) (extend q.val)| ≤ _
  rw [difference,two_mul]
  exact (abs_sub _ _).trans (add_le_add (pair_bound _ _ _ _ _ hu) (pair_bound _ _ _ _ _ hu))

omit [DecidableEq V] in
theorem diagonal_nonneg (A : V → ℤ) : 0 ≤ diagonal R A :=
  fun _ _ => sq_nonneg _

theorem diagonal_sum (i : V) (A : V → ℤ) (x : V) (Q : V → ℤ) (q : Radius V) :
    HasSum (fun n => term R i n x Q q (diagonal R A)) (candidate R i A x Q q) :=
  sum_of_solution R (by positivity) (candidate_bound R i A)
    (diagonal_nonneg R A) (equation R i A) x Q q

theorem diagonal_at_root (i : V) (A : V → ℤ) :
    candidate R i A i 0 full =
      unnormalized R A 1 ^ 2 -
        unnormalized R (A + unit i) 1 * unnormalized R (A - unit i) 1 := by
  change difference R.graph none (some i) (complete (A + 0)) (some i) (extend 1) = _
  rw [add_zero,difference_self _ _ _ _ (by simp),Rotor.extend_some,Pi.one_apply,one_mul,
    ← complete_add,← complete_sub]
  rfl

theorem diagonal_value (i : V) (A : V → ℤ) :
    lift R i (diagonal R A) i 0 full =
      unnormalized R A 1 ^ 2 -
        unnormalized R (A + unit i) 1 * unnormalized R (A - unit i) 1 :=
  (diagonal_sum R i A i 0 full).tsum_eq.trans (diagonal_at_root R i A)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return
end
