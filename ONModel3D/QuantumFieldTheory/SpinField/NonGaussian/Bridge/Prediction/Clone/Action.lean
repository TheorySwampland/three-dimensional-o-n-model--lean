module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Clone.Haar

/-! Multiplication by the physical interaction acts on monomials
by the same raising rule as a further clone contraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Clone

open Filter NormedSpace
open scoped Topology ComplexConjugate
open MeasureTheory StatisticalMechanics.PhaseDiagram XY
variable {I : Type} [DecidableEq I] [Fintype I]

def action (J : I → I → ℝ) (h : I → ℂ) (z : I → ℂ) : ℂ :=
  ((∑ i, conj (h i) * z i) + ∑ i, h i * conj (z i)) +
    ∑ i, ∑ j, (J i j:ℂ) * (z i * conj (z j))

def exponent (J : I → I → ℝ) (h : I → ℂ) (q : I → ℝ) : C(I → Circle,ℂ) where
  toFun x := action J h (amplitude q x)
  continuous_toFun := by
    unfold action amplitude
    fun_prop

def average (I : Type) [Fintype I] : C(I → Circle,ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun F := ∫ x, F x ∂XY.product I
      map_add' F G := integral_add (F.continuous.integrable_of_hasCompactSupport
        (.of_compactSpace _)) (G.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      map_smul' a F := integral_smul a F } 1
    (fun F => by
      have h := norm_integral_le_of_norm_le_const (μ := XY.product I)
        (f := fun x => F x) (Eventually.of_forall fun x => F.norm_coe_le_norm x)
      simpa only [probReal_univ,mul_one,one_mul] using! h)

theorem times_action (J : I → I → ℝ) (h : I → ℂ) (q : I → ℝ)
    (p n : I → ℕ) (F : C(I → Circle,ℂ)) :
    term q p n * (exponent J h q * F) =
      ((∑ i, conj (h i) • (term q (p+single i) n * F)) +
        ∑ i, h i • (term q p (n+single i) * F)) +
        ∑ i, ∑ j, (J i j:ℂ) • (term q (p+single i) (n+single j) * F) := by
  ext x : 1
  simp only [ContinuousMap.mul_apply,ContinuousMap.add_apply,ContinuousMap.sum_apply,
    ContinuousMap.smul_apply,smul_eq_mul,term_left,term_right]
  change _ * (action J h (amplitude q x) * _) = _
  simp only [action,add_mul,mul_add,Finset.sum_mul,Finset.mul_sum,mul_assoc,mul_left_comm,mul_comm]

theorem integral_power (J : I → I → ℝ) (h : I → ℂ) {q : I → ℝ} (hq : 0 ≤ q)
    (p n : I → ℕ) (k : ℕ) :
    average I (term q p n * exponent J h q ^ k) = series J h (circle q) k p n := by
  induction k generalizing p n with
  | zero =>
    rw [pow_zero,mul_one,series]
    exact term_integral hq p n
  | succ k ih =>
    rw [pow_succ',times_action]
    simp only [map_add,map_sum,map_smul,smul_eq_mul,ih,series,move]

omit [DecidableEq I] in
theorem exp_apply (F : C(I → Circle,ℂ)) (x : I → Circle) :
    exp F x = Complex.exp (F x) := by
  have he := expSeries_hasSum_exp (𝕂 := ℂ) F
  have hg := expSeries_hasSum_exp (𝕂 := ℂ) (F x)
  rw [expSeries_apply_eq'] at he hg
  rw [Complex.exp_eq_exp_ℂ]
  have hs := (ContinuousMap.evalCLM ℂ (M := ℂ) x).hasSum he
  apply HasSum.unique hs
  exact hg.congr_fun fun n => by simp [ContinuousMap.evalCLM_apply]

theorem integral_sum (J : I → I → ℝ) (h : I → ℂ) {q : I → ℝ} (hq : 0 ≤ q)
    (p n : I → ℕ) :
    sum J h (circle q) p n = ∫ x, term q p n x * Complex.exp (action J h (amplitude q x))
      ∂XY.product I := by
  have he := expSeries_hasSum_exp (𝕂 := ℂ) (exponent J h q)
  rw [expSeries_apply_eq'] at he
  have hs := (average I).hasSum (he.mul_left (term q p n))
  have hm : HasSum (fun k : ℕ => (k.factorial:ℂ)⁻¹ * series J h (circle q) k p n)
      (average I (term q p n * exp (exponent J h q))) := by
    refine hs.congr_fun (fun k => ?_)
    rw [mul_smul_comm,map_smul,smul_eq_mul,integral_power J h hq]
  refine hm.tsum_eq.trans ?_
  change (∫ x, (term q p n * exp (exponent J h q)) x ∂XY.product I) = _
  apply integral_congr_ae
  filter_upwards with x
  rw [ContinuousMap.mul_apply,exp_apply]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Clone
end
