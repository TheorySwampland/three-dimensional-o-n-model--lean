module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Strength
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.SignBlock

/-! The sign block with nonnegative aligned fields, as in
embedding/association/longitudinal.md, lines 33–38, and
continuity/small.md, lines 68–70. Site charges encode the fields. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial

open Critical.AxialComparison
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open scoped unitInterval

variable {V E : Type} [DecidableEq V] (x y : E → V)

def signCharge : E ⊕ V → V → ℕ :=
  Sum.elim (bondPower x y) (fun v => Pi.single v 1)

variable [Fintype V] [Fintype E]

def signZ (J : E → ℝ) (h : V → ℝ) (u : V → I) : ℝ :=
  numerator Finset.univ (signCharge x y) (strength x y J h u) 0

def signMean (J : E → ℝ) (h : V → ℝ) (p : V → ℕ) (u : V → I) : ℝ :=
  expectation Finset.univ (signCharge x y) (strength x y J h u) p

private theorem continuous_numerator (p : V → ℕ) :
    Continuous fun A : E ⊕ V → ℝ => numerator Finset.univ (signCharge x y) A p := by
  unfold numerator boltzmann
  refine continuous_finsetSum _ fun ω _ => Continuous.mul_const ?_ _
  exact (continuous_finsetSum _ fun e _ => (continuous_apply e).mul_const _).rexp

theorem continuous_signZ (J : E → ℝ) (h : V → ℝ) : Continuous (signZ x y J h) :=
  (continuous_numerator x y 0).comp (continuous_strength x y J h)

theorem signZ_pos (J : E → ℝ) (h : V → ℝ) (u : V → I) : 0 < signZ x y J h u :=
  partition_pos _ _ _

theorem continuous_signMean (J : E → ℝ) (h : V → ℝ) (p : V → ℕ) :
    Continuous (signMean x y J h p) :=
  ((continuous_numerator x y p).comp (continuous_strength x y J h)).div
    (continuous_signZ x y J h) fun u => (signZ_pos x y J h u).ne'

theorem signMean_le_one (J : E → ℝ) (h : V → ℝ) (p : V → ℕ) (u : V → I) :
    signMean x y J h p u ≤ 1 := by
  refine (div_le_one (signZ_pos x y J h u)).mpr (Finset.sum_le_sum fun ω _ => ?_)
  rw [monomial_zero]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans_eq (monomial_abs p ω))
    (Real.exp_pos _).le

variable {J : E → ℝ} {h : V → ℝ}

theorem blockPartition_signZ (hJ : 0 ≤ J) (hh : 0 ≤ h) :
    BlockPartition (signZ x y J h) :=
  blockPartition_of_strength x y hJ hh (continuous_numerator x y 0)
    (partition_pos _ _) (sign_partition_lattice _)

theorem signMean_nonneg (hJ : 0 ≤ J) (hh : 0 ≤ h) (p : V → ℕ) (u : V → I) :
    0 ≤ signMean x y J h p u :=
  sign_expectation_nonneg _ (strength_nonneg x y hJ hh u) p

theorem signMean_mem (hJ : 0 ≤ J) (hh : 0 ≤ h) (p : V → ℕ) (u : V → I) :
    signMean x y J h p u ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨signMean_nonneg x y hJ hh p u, signMean_le_one x y J h p u⟩

theorem monotone_signMean (hJ : 0 ≤ J) (hh : 0 ≤ h) (p : V → ℕ) :
    Monotone (signMean x y J h p) :=
  fun u _ huv => sign_expectation_mono _ (strength_nonneg x y hJ hh u)
    (monotone_strength x y hJ hh huv) p

theorem signMean_mul_le (hJ : 0 ≤ J) (hh : 0 ≤ h) (p q : V → ℕ) (u : V → I) :
    signMean x y J h p u * signMean x y J h q u ≤ signMean x y J h (p + q) u := by
  have hz := partition_pos Finset.univ (signCharge x y) (strength x y J h u)
  unfold signMean expectation
  rw [div_mul_div_comm, div_le_iff₀ (mul_pos hz hz), ← mul_assoc, div_mul_cancel₀ _ hz.ne',
    mul_comm _ (numerator _ _ _ 0)]
  exact numerator_mul_le _ _ _ (fun e _ => strength_nonneg x y hJ hh u e) p q

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial
end
end
