module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Displace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Energy.Perturb
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! # Equal-length heat insertions for both signed moment tests -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency

open Filter Complex Metric Set
open scoped Topology

open Polynomial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (A X Y : E →L[ℂ] E) (odd : Bool) (m L : ℕ)

/-- A signed insertion of X on either side of Y, with fixed total heat length 2L. -/
def displaced : E →L[ℂ] E :=
  (∑ j ∈ Finset.range (100*m+1), (test odd m).coeff j • (A^(L-j) * X * A^j)) * Y * A^L
    - phase odd • (A^L * Y *
      (∑ j ∈ Finset.range (100*m+1), (test odd m).coeff j • (A^j * X * A^(L-j))))

/-- The two readings with the same heat interval on each side. -/
def centered : E →L[ℂ] E :=
  A^L * X * aeval A (test odd m) * Y * A^L
    - phase odd • (A^L * Y * aeval A (test odd m) * X * A^L)

theorem displaced_sub_centered :
    displaced A X Y odd m L - centered A X Y odd m L =
      leftError (test odd m) (100*m) L A X * Y * A^L -
        phase odd • (A^L * Y * rightError (test odd m) (100*m) L A X) := by
  rw [displaced,centered,sub_sub_sub_comm,← smul_sub,leftError_eq _ (test_degree odd m),
    rightError_eq _ (test_degree odd m)]
  simp only [sub_mul,mul_sub,mul_assoc]

theorem norm_phase : ‖phase odd‖ = 1 := by
  cases odd <;> simp [phase]

variable [CompleteSpace E] [FiniteDimensional ℂ E]

theorem displaced_bound (hp : A.IsPositive) (hn : ‖A‖ ≤ 1) (hL : 1400*m ≤ L) :
    ‖displaced A X Y odd m L - centered A X Y odd m L‖ ≤
      2 * allowance m L * ‖X‖ * ‖Y‖ := by
  have hl := left_bound A hp hn odd hL X
  have hr := right_bound A hp hn odd hL X
  have ht := Energy.contract_pow hn L
  have ha := allowance_nonneg m L
  rw [displaced_sub_centered]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,norm_phase,one_mul]
  refine (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))).trans ?_
  calc
    _ ≤ (allowance m L * ‖X‖ * ‖Y‖) * 1 + (1 * ‖Y‖) * (allowance m L * ‖X‖) := by
      gcongr
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency
end
