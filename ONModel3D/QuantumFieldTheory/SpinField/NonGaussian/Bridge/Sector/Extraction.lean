module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Read

/-! First-chain extraction with an arbitrary finite table of external legs.
The remaining response is bounded by the original one. This is the
single-copy Wick upper bound used in the marginal comparison of
`non-gaussianity/branch/erasure.md`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector

variable {I E : Type} [Fintype I] [Fintype E] (g : Graph I E)

/-- Unnormalized two-point function summed over a fixed endpoint window. -/
def endpoint (q : I → ℝ) (w : I → ℝ) (a : I) : ℝ :=
  ∑ b, w b * source g q a b

theorem continuous_endpoint (w : I → ℝ) (a : I) : Continuous fun q => endpoint g q w a :=
  continuous_finsetSum _ fun b _ => continuous_const.mul (continuous_source g a b)

variable [DecidableEq I]

theorem endpoint_step (q : I → ℝ) (hq : 0 ≤ q) (w : I → ℝ) (a : I) :
    endpoint g q w a =
      (∫ t in (0 : ℝ)..q a, vacuum g (Function.update q a t) * w a) +
      ∑ j, g.jump a j * ∫ t in (0 : ℝ)..q a, endpoint g (Function.update q a t) w j := by
  unfold endpoint
  conv_lhs => arg 2; ext b; rw [source_step g q hq,mul_add]
  rw [Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
    · rw [ite_eq_left rfl,intervalIntegral.integral_mul_const,mul_comm]
    · exact fun b _ hb => by rw [ite_eq_right hb.symm,mul_zero]
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_finsetSum,Finset.mul_sum]
    · exact Finset.sum_congr rfl fun _ _ => by
        rw [intervalIntegral.integral_const_mul,mul_left_comm]
    · exact fun b _ => ((continuous_const (y := w b)).mul
        ((continuous_source g j b).comp (continuous_section q a))).intervalIntegrable _ _

/-- Freeze the terminal response at its value before the chain was read. -/
theorem tagged_le_endpoint {Q : I → ℝ} (hQ : 0 ≤ Q) (p n : I → ℕ) (a : I) :
    tagged g Q (p + Pi.single a 1) n ≤ endpoint g Q (terminal g Q p n) a := by
  refine Sector.compare g (F := fun i q => tagged g q (p + Pi.single i 1) n)
    (G := fun i q => endpoint g q (terminal g Q p n) i)
    (fun i => continuous_tagged g _ _) (fun i => continuous_endpoint g _ i) hQ ?_ a
  intro q hq hl i
  right
  rw [tagged_terminal_step g q hq,endpoint_step g q hq,add_sub_add_comm]
  refine add_le_of_nonpos_left (sub_nonpos.mpr ?_)
  have hu := continuous_section q i
  refine intervalIntegral.integral_mono_on (show 0 ≤ q i from hq i) ?_ ?_ ?_
  · exact (((continuous_vacuum g).comp hu).mul
      ((continuous_terminal g p n i).comp hu)).intervalIntegrable _ _
  · exact (((continuous_vacuum g).comp hu).mul
      (continuous_const (y := terminal g Q p n i))).intervalIntegrable _ _
  · intro t ht
    exact mul_le_mul_of_nonneg_left (terminal_mono g ((update_le q i ht.2).trans hl) p n i)
      (vacuum_pos g _).le

/-- Pair one positive leg and sum over the negative labels. Coincident
negative labels contribute with their full multiplicity. -/
theorem residual_extract {q : I → ℝ} (hq : 0 ≤ q) (p n : I → ℕ) (a : I) :
    residual g q (p + Pi.single a 1) n ≤
      ∑ b, (n b : ℝ) * residual g q p (n - Pi.single b 1) * response g q a b := by
  rw [residual]
  refine (div_le_div_of_nonneg_right (tagged_le_endpoint g hq p n a) (vacuum_pos g q).le).trans_eq ?_
  rw [endpoint,Finset.sum_div]
  exact Finset.sum_congr rfl fun b _ => by rw [terminal,response_eq,mul_div_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector
end
