module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Split
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment.Center

/-! On a larger exact record that separates the endpoints,
the joint prediction factors. Jensen and Cauchy then transfer
the two sixteenth moments to one covariance eighth moment. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

noncomputable section

open NonGaussian.Bridge NonGaussian.Bridge.Prediction
open MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Capacity
open scoped Topology ComplexConjugate InnerProductSpace ENNReal
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
open StatisticalMechanics.FixedCenter.Five
variable {K : Type} [Fintype K]
namespace Channel

variable (A : Channel I K) (g : NonGaussian.Bridge.Graph I E) (S : Finset I)
    (ξ : I → Spin 2)
    (y : K → ℝ)
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded integral_mul_sq_le)

theorem value_bounded {F : (I → Spin 2) → ℝ} (hf : Continuous F) {M : ℝ}
    (hM : ∀ σ, |F σ| ≤ M) : Bounded (A.value g S F) :=
  ⟨(A.forecast_cont g S hf).measurable, M, fun _ => A.forecast_bound g S _ _ hM⟩

omit [Fintype I] [DecidableEq I] in
theorem coord_pair (i j : Fin 2) (a b : I) (σ : I → Spin 2) :
    |coord i a σ * coord j b σ| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (coord_bound j b _)).trans (coord_bound i a _)

def productMean (i j : Fin 2) (a b : I) :=
  ∫ z, (A.value g S (coord i a) z * A.value g S (coord j b) z)^8
    ∂(A.joint g S).toMeasure

theorem productMean_le {i j : Fin 2} {a b : I} {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V)
    (ha : A.estimate g S (coord i a) 16 ≤ U^2)
    (hb : A.estimate g S (coord j b) 16 ≤ V^2) :
    A.productMean g S i j a b ≤ U*V := by
  have hx := (A.value_bounded g S (coord_cont i a) (coord_bound i a)).pow 8
  have hy := (A.value_bounded g S (coord_cont j b) (coord_bound j b)).pow 8
  have hs := integral_mul_sq_le (A.joint g S).toMeasure hx hy
  have hn : 0 ≤ A.estimate g S (coord j b) 16 :=
    integral_nonneg fun _ => (by decide : Even 16).pow_nonneg _
  have he : A.productMean g S i j a b ^ 2 ≤ (U*V)^2 := by
    rw [mul_pow]
    refine le_trans ?_ (mul_le_mul ha hb hn (sq_nonneg U))
    simpa only [productMean,estimate,mul_pow,← pow_mul,show 8*2 = (16:ℕ) by decide] using hs
  exact (le_abs_self _).trans ((sq_le_sq.mp he).trans_eq (abs_of_nonneg (mul_nonneg hU hV)))

theorem covariance_eighth (i j : Fin 2) (a b : I) :
    A.moment g S i j a b 8 ≤ 128 * (A.estimate g S
      (fun σ => coord i a σ * coord j b σ) 8 + A.productMean g S i j a b) := by
  have hx := A.value_bounded g S (coord_cont i a) (coord_bound i a)
  have hy := A.value_bounded g S (coord_cont j b) (coord_bound j b)
  have hz := A.value_bounded g S ((coord_cont i a).fun_mul (coord_cont j b)) (coord_pair i j a b)
  rw [A.moment_joint,estimate,productMean,← integral_add ((hz.pow 8).integrable _)
    (((hx.mul hy).pow 8).integrable _),← integral_const_mul]
  refine integral_mono ((((hz.sub (hx.mul hy)).abs).pow 8).integrable (A.joint g S).toMeasure)
    ((((hz.pow 8).add ((hx.mul hy).pow 8)).const_mul 128).integrable _) ?_
  intro z
  simp only [cov,value,Even.pow_abs (by decide : Even 8),sub_eq_add_neg]
  refine ((by decide : Even 8).add_pow_le).trans_eq ?_
  rw [Even.neg_pow (by decide : Even 8)]
  norm_num


theorem two_roots {D U : Finset I} (hs : S ⊆ D) (hd : Split g D U)
    {a b : I} (ha : a ∈ U) (hb : b ∉ U) {i j : Fin 2} {P Q : ℝ}
    (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (hx : A.estimate g D (coord i a) 16 ≤ P^2)
    (hy : A.estimate g D (coord j b) 16 ≤ Q^2) :
    A.moment g S i j a b 8 ≤ 256 * (P*Q) := by
  have hm := A.estimate_mono g S hs (by decide : Even 8)
    ((coord_cont i a).fun_mul (coord_cont j b)) (coord_pair i j a b)
  have hk : A.estimate g D (fun σ => coord i a σ * coord j b σ) 8 =
      A.productMean g D i j a b := by
    simp only [estimate,productMean,value,Split.factor _ A _ hd ha hb i j]
  rw [hk] at hm
  have ht := A.productMean_le g D hp hq hx hy
  have hl := A.productMean_le g S hp hq
    ((A.estimate_mono g S hs (by decide : Even 16) (coord_cont i a) (coord_bound i a)).trans hx)
    ((A.estimate_mono g S hs (by decide : Even 16) (coord_cont j b) (coord_bound j b)).trans hy)
  linarith only [A.covariance_eighth g S i j a b, hm, ht, hl]

end Channel

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
