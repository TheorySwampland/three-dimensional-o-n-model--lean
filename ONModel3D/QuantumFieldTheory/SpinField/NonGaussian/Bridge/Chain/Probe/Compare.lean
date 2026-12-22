module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks.Dose

/-! All oriented magnetic terms decrease under removal of radii, including the zero-leg and one-chain terms. Read the mixed moment in the endpoint measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe

open MeasureTheory Occupation
open scoped ENNReal
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {g : Graph I E} {q r w : I → ℝ} {a b x : I} {p n : I → ℕ}
    {T : Table I} {k m : ℕ}

variable {J : Type} [DecidableEq J] {S U : Finset J} {j : J}
    {Y : J → I} {L : (I → ℕ) → (I → ℕ) → ℝ}

theorem tap_mono (g : Graph I E) (hw : 0 ≤ w) (hu : r ≤ q) (k : ℕ) (p n : I → ℕ) :
    (tap w)^[k] (base g) p n r / vacuum g r ≤
      (tap w)^[k] (base g) p n q / vacuum g q := by
  induction k generalizing p n with
  | zero => exact Sector.residual_mono g hu p n
  | succ k ih =>
    simp only [Function.iterate_succ_apply',tap_apply,ContinuousMap.sum_apply,
      ContinuousMap.smul_apply,smul_eq_mul,active,ContinuousMap.add_apply,Finset.sum_div,
      mul_div_assoc,add_div]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (add_le_add (ih _ _) (ih _ _)) (hw i)

theorem mixed_mono (g : Graph I E) (hw : 0 ≤ w) (hu : r ≤ q) (k : ℕ)
    (Y : J → I) (S : Finset J) : mixed g w k Y S r ≤ mixed g w k Y S q := by
  unfold mixed signs
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ =>
    div_le_div_of_nonneg_right (tap_mono g hw hu _ _ _) (pairing_pos _).le) (by positivity)

theorem mixed_cont (g : Graph I E) (w : I → ℝ) (k : ℕ) (Y : J → I) (S : Finset J) :
    Continuous (mixed g w k Y S) := by
  unfold mixed signs
  exact (continuous_finsetSum _ fun _ _ =>
    ((ContinuousMap.continuous _).div (continuous_vacuum _)
      (fun x => (vacuum_pos ..).ne')).div_const _).div_const _

theorem terminal_cont (g : Graph I E) (Y : J → I) (S : Finset J) (q : I → ℝ) :
    Continuous (terminal g Y S q) := by
  unfold terminal spendOn harmonic signs
  refine continuous_finsetSum _ fun U _ => ?_
  apply Continuous.mul
  · fun_prop
  apply Continuous.div_const
  exact continuous_finsetSum _ fun _ _ => Sector.continuous_residual ..

theorem unmarked (g : Graph I E) (w : I → ℝ) (Y : J → I) (S : Finset J) (q : I → ℝ) :
    mixed g w 0 Y S q = harmonic g Y S q := by
  simp only [mixed,mul_zero,Function.iterate_zero_apply,pairing, Nat.factorial_zero,Nat.cast_one,
    div_one]
  rfl

theorem ensemble_reading (g : Graph I E) (hw : 0 ≤ w) (k : ℕ) (Y : J → I) (S : Finset J) :
    mixed g w k Y S 1 = ∫ r, terminal g Y S 1 r ∂Marks.ensemble g w k := by
  have hn (r : I → ℝ) (hr : 0 ≤ r) (hu : r ≤ 1) : 0 ≤ terminal g Y S 1 r := by
    rw [terminal_eq _ _ _ _ hr]
    exact div_nonneg (positive g 1 _ 0 0 r hr hu) (vacuum_pos _ _).le
  rw [← ENNReal.ofReal_eq_ofReal_iff (mixed_nonneg g hw zero_le_one Y S k)
    (Marks.integral_nonneg g w k hn), Marks.integral_eq g hw k (terminal_cont ..) hn]
  have he := Marks.iterate_congr (mix g w w) k (F := observe (table g 1 (S.toList.map Y)))
    (H := fun r => Z g r * ENNReal.ofReal (terminal g Y S 1 r)) zero_le_one
    (fun _ hr _ => terminal_observe g Y S _ hr)
  rw [← he,paths g hw,mul_comm (Z g 1),ENNReal.mul_div_cancel_right (Z_pos g 1).ne' (Z_top g 1)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe
end
