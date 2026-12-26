module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Series.Definition
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Inversion

/-! The vertical weights need not be positive. Absolute convergence
survives exchange of the two orientations, and replacing the field by
its absolute value controls the sum of a signed observable. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group

open StatisticalMechanics.PhaseDiagram

variable {I : Type} [Fintype I] {v : I → ℝ} {F G : Payoff I}

theorem rate_nonneg (hv : 0 ≤ v) (m : Counts I) : 0 ≤ rate v m :=
  mul_nonneg (XY.Current.weight_nonneg hv _) (XY.Current.weight_nonneg hv _)

theorem abs_rate (v : I → ℝ) (m : Counts I) : |rate v m| = rate |v| m := by
  have hw (a : I → ℕ) : |XY.Current.weight v a| = XY.Current.weight |v| a := by
    simp only [XY.Current.weight, Finset.abs_prod, abs_div, abs_pow, Nat.abs_cast, Pi.abs_apply]
  rw [rate, abs_mul, hw, hw, rate]

theorem summable_rate (v : I → ℝ) : Summable (rate v) := by
  have h := (XY.Current.summable_weight v).norm
  exact (h.mul_norm h).of_norm

theorem rate_swap (v : I → ℝ) (m : Counts I) : rate v m.swap = rate v m :=
  mul_comm _ _

theorem SummableAt.summable (hF : SummableAt v F) :
    Summable (fun m : Counts I => rate v m * F m.1 m.2) := hF

theorem SummableAt.hasSum (hF : SummableAt v F) :
    HasSum (fun m : Counts I => rate v m * F m.1 m.2) (mix v F) :=
  hF.summable.hasSum

theorem SummableAt.swap (hF : SummableAt v F) : SummableAt v (fun a b => F b a) := by
  refine ((Equiv.prodComm _ _).summable_iff.mpr hF.summable).congr fun m => ?_
  change rate v m.swap * F m.2 m.1 = _
  rw [rate_swap]

theorem mix_swap (v : I → ℝ) (F : Payoff I) : mix v (fun a b => F b a) = mix v F := by
  unfold mix
  rw [← (Equiv.prodComm _ _).tsum_eq (fun m : Counts I => rate v m * F m.1 m.2)]
  exact tsum_congr fun m => congrArg (· * F m.2 m.1) (rate_swap v m).symm

theorem SummableAt.abs (hF : SummableAt v F) : SummableAt |v| (fun a b => |F a b|) := by
  refine hF.summable.abs.congr fun m => ?_
  rw [abs_mul, abs_rate]

theorem SummableAt.mono (hG : SummableAt v G) (h : ∀ a b, |F a b| ≤ G a b) :
    SummableAt v F := by
  refine Summable.of_norm_bounded hG.summable.abs fun m => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left ((h _ _).trans (le_abs_self _)) (abs_nonneg _)

theorem SummableAt.const (v : I → ℝ) (c : ℝ) : SummableAt v (fun _ _ => c) :=
  (summable_rate v).mul_right c

theorem SummableAt.of_bounded (v : I → ℝ) {F : Payoff I} {C : ℝ}
    (h : ∀ a b, |F a b| ≤ C) : SummableAt v F :=
  (SummableAt.const v C).mono h

theorem SummableAt.add (hF : SummableAt v F) (hG : SummableAt v G) :
    SummableAt v (fun a b => F a b + G a b) := by
  simp only [SummableAt, mul_add]
  exact hF.summable.add hG.summable

theorem SummableAt.sub (hF : SummableAt v F) (hG : SummableAt v G) :
    SummableAt v (fun a b => F a b - G a b) := by
  simp only [SummableAt, mul_sub]
  exact hF.summable.sub hG.summable

theorem SummableAt.const_mul (hF : SummableAt v F) (c : ℝ) :
    SummableAt v (fun a b => c * F a b) := by
  simp only [SummableAt, mul_left_comm _ c]
  exact hF.summable.mul_left c

theorem SummableAt.mul_const (hF : SummableAt v F) (c : ℝ) :
    SummableAt v (fun a b => F a b * c) := by
  simp only [mul_comm _ c]
  exact hF.const_mul c

theorem mix_add (hF : SummableAt v F) (hG : SummableAt v G) :
    mix v (fun a b => F a b + G a b) = mix v F + mix v G := by
  simp only [mix, mul_add, hF.summable.tsum_add hG.summable]

theorem mix_sub (hF : SummableAt v F) (hG : SummableAt v G) :
    mix v (fun a b => F a b - G a b) = mix v F - mix v G := by
  simp only [mix, mul_sub, hF.summable.tsum_sub hG.summable]

theorem mix_const_mul (v : I → ℝ) (c : ℝ) (F : Payoff I) :
    mix v (fun a b => c * F a b) = c * mix v F := by
  simp only [mix, mul_left_comm _ c, tsum_mul_left]

theorem mix_mul_const (v : I → ℝ) (F : Payoff I) (c : ℝ) :
    mix v (fun a b => F a b * c) = mix v F * c := by
  simp only [mul_comm _ c, mix_const_mul]

theorem mix_mono (hv : 0 ≤ v) (hF : SummableAt v F) (hG : SummableAt v G)
    (h : ∀ a b, F a b ≤ G a b) : mix v F ≤ mix v G :=
  hF.summable.tsum_le_tsum (fun m => mul_le_mul_of_nonneg_left (h _ _) (rate_nonneg hv m))
    hG.summable

theorem mix_nonneg (hv : 0 ≤ v) (hF : ∀ a b, 0 ≤ F a b) : 0 ≤ mix v F :=
  tsum_nonneg fun m => mul_nonneg (rate_nonneg hv m) (hF _ _)

theorem abs_mix_le (v : I → ℝ) (F : Payoff I) : |mix v F| ≤ mix |v| (fun a b => |F a b|) := by
  by_cases hF : SummableAt v F
  · simpa only [Real.norm_eq_abs, abs_mul, abs_rate, mix] using
      norm_tsum_le_tsum_norm hF.summable.norm
  · rw [show mix v F = 0 from tsum_eq_zero_of_not_summable hF, abs_zero]
    exact mix_nonneg (abs_nonneg v) fun _ _ => abs_nonneg _

variable {J : Type} (s : Finset J) (H : J → Payoff I)

theorem hasSum_finsetSum (h : ∀ j ∈ s, SummableAt v (H j)) :
    HasSum (fun m : Counts I => rate v m * ∑ j ∈ s, H j m.1 m.2) (∑ j ∈ s, mix v (H j)) := by
  simp only [Finset.mul_sum]
  exact hasSum_sum (fun j hj => (h j hj).hasSum)

theorem SummableAt.finsetSum (h : ∀ j ∈ s, SummableAt v (H j)) :
    SummableAt v (fun a b => ∑ j ∈ s, H j a b) :=
  (hasSum_finsetSum s H h).summable

theorem mix_finsetSum (h : ∀ j ∈ s, SummableAt v (H j)) :
    mix v (fun a b => ∑ j ∈ s, H j a b) = ∑ j ∈ s, mix v (H j) :=
  (hasSum_finsetSum s H h).tsum_eq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group
