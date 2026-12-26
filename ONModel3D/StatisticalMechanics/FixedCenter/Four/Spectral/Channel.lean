module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Information.High
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Band.Square
import Mathlib.Tactic

/-! Gaussian linearization and entropy variation on a finite probe group.
The cost of a projection is proportional to the number of test rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral

open MeasureTheory LeeYang PhaseDiagram Moderate
open scoped Matrix

variable {I T : Type} [Fintype I] [Fintype T] {N : ℕ+} {a b : Fin N}

open Information

variable {Ω κ : Type} [TopologicalSpace Ω] [Fintype κ]
  [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ]
  {C : ℝ} (B : Channel Ω κ) (E : Expectation Ω)

private theorem square_exp (hC : 0 < C) (Z : I → κ → ℝ)
    (h : ∀ w : I → ℝ, ∑ j, B.ref j * Real.exp (∑ i, w i * Z i j) ≤
      Real.exp (C * ∑ i, w i ^ 2)) :
    ∑ j, B.ref j * Real.exp ((8*C)⁻¹ * ∑ i, (Z i j)^2) ≤
      Real.exp ((1/2:ℝ) * Fintype.card I) := by
  let μ := ∑ j : κ, (B.ref j).toNNReal • Measure.dirac j
  have hi (f : κ → ℝ) : (∫ j, f j ∂μ) = ∑ j, B.ref j * f j := by
    rw [integral_finsetSum_measure]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def,
        Real.coe_toNNReal _ (B.ref_pos j).le, smul_eq_mul]
    · intro j _
      exact (integrable_dirac (by simp)).smul_measure_nnreal
  have hm (w : I → ℝ) : (∫ j, Real.exp (∑ i, w i * Z i j) ∂μ) ≤
      Real.exp (0 + C * ∑ i, (1:ℝ)^2 * w i ^ 2) := by
    simpa only [hi, one_pow, one_mul, zero_add] using h w
  have ht : 4*C*(8*C)⁻¹ = 1/2 := by field_simp; norm_num
  have he := Five.Band.integral_square (Z := Z) μ hC.le
    (by positivity : (0:ℝ) ≤ (8*C)⁻¹) (fun _ => continuous_of_discreteTopology)
    (b := fun _ => 1) (L := 1) (fun _ => ⟨zero_le_one, le_rfl⟩) hm (by rw [ht]; norm_num)
  simpa only [hi, ht, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, zero_add] using he

theorem entropy_square (hC : 0 < C) (Z : I → κ → ℝ)
    (h : ∀ w : I → ℝ, ∑ j, B.ref j * Real.exp (∑ i, w i * Z i j) ≤
      Real.exp (C * ∑ i, w i ^ 2)) :
    (∑ j, B.mass E j * ∑ i, Z i j ^ 2) ≤
      8 * C * (B.entropy E + (1/2:ℝ) * Fintype.card I) := by
  let ψ (j : κ) := (8*C)⁻¹ * (∑ i, Z i j ^ 2) - (1/2:ℝ) * Fintype.card I
  have hψ : ∑ j, B.ref j * Real.exp (ψ j) ≤ 1 := by
    simp only [ψ, Real.exp_sub, ← mul_div_assoc, ← Finset.sum_div]
    exact (div_le_one (Real.exp_pos _)).mpr (square_exp B hC Z h)
  have hv := B.variation E hψ
  simp only [ψ, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    mul_left_comm (B.mass E _) (8*C)⁻¹, ← Finset.mul_sum, B.mass_sum, one_mul] at hv
  exact (inv_mul_le_iff₀ (by positivity)).mp (sub_le_iff_le_add.mp hv)

omit [TopologicalSpace κ] [DiscreteTopology κ] [MeasurableSpace κ] [BorelSpace κ] in
theorem signal_square {f : Ω → ℝ} (hf : Continuous f) (Z : κ → ℝ)
    (h : ∀ x, ∑ j, B.prob j x * Z j = f x) :
    E (fun x => f x ^ 2) ≤ ∑ j, B.mass E j * Z j ^ 2 := by
  have hc (j : κ) : Continuous fun x => Z j ^ 2 * B.prob j x := (B.cont j).const_mul _
  have he : (∑ j, B.mass E j * Z j ^ 2) =
      E (fun x => ∑ j, Z j ^ 2 * B.prob j x) := by
    rw [E.sum _ hc]
    exact Finset.sum_congr rfl fun j _ => (mul_comm _ _).trans (E.mul _ (B.cont j)).symm
  rw [he]
  refine E.mono (hf.pow 2) (continuous_finsetSum _ fun j _ => hc j) fun x => ?_
  have hp := Finset.sum_nonneg (s := Finset.univ) fun j _ =>
    mul_nonneg (B.pos j x).le (sq_nonneg (Z j - f x))
  have hj (j : κ) : B.prob j x * (Z j - f x)^2 =
      Z j ^ 2 * B.prob j x - 2 * f x * (B.prob j x * Z j) + f x ^ 2 * B.prob j x := by ring
  simp only [hj, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h,
    B.total, mul_one] at hp
  linarith only [hp]

/-- A fixed record gives the second moment test in every orthogonal
family. The reference exponential cost is uniform over that family. -/
theorem projection_test (hC : 0 < C) (Z : T → κ → ℝ) (X : T → Ω → ℝ)
    (hX : ∀ x, Continuous (X x)) (l : ℝ)
    (hs : ∀ x ω, ∑ j, B.prob j ω * Z x j = l * X x ω)
    (h : ∀ w : T → ℝ, ∑ j, B.ref j * Real.exp (∑ x, w x * Z x j) ≤
      Real.exp (C * ∑ x, w x ^ 2))
    {Q : I → T → ℝ} (hQ : Contract Q) :
    l^2 * ∑ i, E (fun ω => (∑ x, Q i x * X x ω)^2) ≤
      8 * C * (B.entropy E + (1/2:ℝ) * Fintype.card I) := by
  let Y (i : I) (j : κ) := ∑ x, Q i x * Z x j
  let F (i : I) (ω : Ω) := ∑ x, Q i x * X x ω
  have hf (i : I) : Continuous (F i) := continuous_finsetSum _ fun x _ => (hX x).const_mul _
  have he (i : I) (ω : Ω) : ∑ j, B.prob j ω * Y i j = l * F i ω := by
    simp only [Y, F, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [mul_left_comm (B.prob _ _) (Q i x), ← Finset.mul_sum, hs]
    ring
  have hm (w : I → ℝ) : ∑ j, B.ref j * Real.exp (∑ i, w i * Y i j) ≤
      Real.exp (C * ∑ i, w i ^ 2) := by
    have hv (j : κ) : ∑ i, w i * Y i j = ∑ x, (∑ i, w i * Q i x) * Z x j := by
      simp only [Y, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    simp only [hv]
    exact (h _).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hQ w) hC.le))
  refine le_trans ?_ (entropy_square B E hC Y hm)
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  have hx : E (fun ω => (l * F i ω)^2) = l^2 * E (fun ω => (F i ω)^2) := by
    simp only [mul_pow]
    exact E.mul _ ((hf i).pow 2)
  exact hx.ge.trans (signal_square B E ((hf i).const_mul l) (Y i) (he i))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral
end
