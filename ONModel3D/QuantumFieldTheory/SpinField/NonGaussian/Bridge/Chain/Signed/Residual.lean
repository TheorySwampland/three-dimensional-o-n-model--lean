module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed.Trial

/-! Separate the constant residual reading from the marks spent by the chains, on an arbitrary finite graph. Each replacement costs an integrated loss tested against one higher time moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed

open MeasureTheory Filter Set
open scoped ENNReal Topology
open LeeYang.Truncation Panel
variable {J : Type} [Fintype J] [DecidableEq J]

namespace Trial
variable (A : Trial J)

theorem left_zero (S : Finset J) : A.left 0 S = A.read S 1 := by
  have hn : ∀ r, 0 ≤ r → r ≤ 1 → 0 ≤ A.read S r := fun r _ _ =>
    Panel.background_nonneg _ A.double _ _
  have hi := Marks.integral_eq A.graph A.ordinary 0 (continuous_background _ A.W S) hn
  rw [iterate, mul_comm (Z A.graph 1), ENNReal.mul_div_cancel_right
    (Z_pos _ _).ne' (Z_top _ _)] at hi
  exact (ENNReal.ofReal_eq_ofReal_iff (A.left_bound 0 S).1 (hn _ zero_le_one le_rfl)).mp hi

theorem left_empty (k : ℕ) : A.left k ∅ = A.power k := by
  simp only [left,read,background_empty,law,integral_const,Marks.family_real _ A.ordinary,
    smul_eq_mul,mul_one]
  rfl

theorem remainder_bound (k : ℕ) (U S : Finset J) :
    |A.remainder k U S| ≤ Real.sqrt (A.time k (U.card*2)) *
      Real.sqrt (A.read S 1 * (A.power k * A.read S 1 - A.left k S)) := by
  have hi := Marks.ensemble_finite A.graph A.ordinary k
  have hh := Marks.test A.graph A.ordinary k A.double A.envelope U (B := A.read S 1)
    (f := fun r => A.read S 1 - A.read S r)
    (continuous_const.sub (continuous_background ..)) (fun r _ hu =>
      ⟨sub_nonneg.mpr (background_mono _ A.double _ hu),
        sub_le_self _ (Panel.background_nonneg _ A.double _ _)⟩)
  rw [integral_sub (integrable_const _) (Marks.ensemble_integrable _ A.ordinary k
    (continuous_background ..)),integral_const,Marks.family_real _ A.ordinary,smul_eq_mul] at hh
  exact hh

theorem remainder_eq (k : ℕ) (U S : Finset J) :
    (∫ r, A.product U r * A.read S r ∂A.law k) =
      A.moment k U * A.read S 1 - A.remainder k U S := by
  have ha := Marks.ensemble_integrable A.graph A.ordinary k (Marks.total_cont A.W U 1)
  have hb : Integrable (fun r => A.product U r * A.read S r) (A.law k) :=
    Marks.ensemble_integrable _ A.ordinary _ ((Marks.total_cont ..).mul (continuous_background ..))
  rw [remainder]
  simp_rw [mul_sub]
  rw [integral_sub (ha.mul_const _) hb,integral_mul_const]
  exact (sub_sub_cancel (A.moment k U * A.read S 1) _).symm

theorem formula (S : Finset J) (k : ℕ) :
    A.joint k S 1 = A.left k S +
      ∑ U ∈ S.powerset.erase ∅,
        (A.moment k U * A.read (S \ U) 1 - A.remainder k U (S \ U)) := by
  rw [joint,mixed_formula _ A.ordinary,← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset S)]
  congr 1
  · simp [Marks.total,left,read,law]
  exact Finset.sum_congr rfl fun U _ => A.remainder_eq _ _ _
theorem joint_sum (S : Finset J) (k : ℕ) :
    A.joint k S 1 = ∑ U ∈ S.powerset,
      (A.moment k U * A.read (S \ U) 1 - A.remainder k U (S \ U)) := by
  rw [joint,mixed_formula _ A.ordinary]
  exact Finset.sum_congr rfl fun U _ => A.remainder_eq _ _ _
end Trial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed
end
