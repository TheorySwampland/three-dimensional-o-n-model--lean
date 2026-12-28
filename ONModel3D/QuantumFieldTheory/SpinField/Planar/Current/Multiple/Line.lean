module

public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Holomorphic extension along one ray

Vectors with the Gram kernel (1 - xy)^(-a) have the same linear readings
as explicit power sequences. Every bounded linear functional therefore
extends from the ray to a complex disk, with a bound by its norm.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple

open Metric Filter
open scoped Topology RealInnerProductSpace

/-- Equal Gram matrices give the same readings, with no loss of norm. -/
theorem transfer {I H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (a : I → H) (b : I → E) (hg : ∀ i j, ⟪a i, a j⟫ = ⟪b i, b j⟫) (o : H) :
    ∃ w : E, ‖w‖ ≤ ‖o‖ ∧ ∀ i, ⟪o, a i⟫ = ⟪w, b i⟫ := by
  let A := Finsupp.linearCombination ℝ a
  let B := Finsupp.linearCombination ℝ b
  have hn (c : I →₀ ℝ) : ‖A c‖ = ‖B c‖ := by
    have hs : ‖A c‖ ^ 2 = ‖B c‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      simp only [A, B, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
        real_inner_smul_left, real_inner_smul_right, hg]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs
  let f : (I →₀ ℝ) →ₗ[ℝ] ℝ := (innerSL ℝ o).toLinearMap.comp A
  have hf (c : I →₀ ℝ) : f c = ⟪o, A c⟫ := rfl
  have hk : LinearMap.ker B ≤ LinearMap.ker f := by
    intro c hc
    have h₀ : A c = 0 := norm_eq_zero.mp (by rw [hn, LinearMap.mem_ker.mp hc, norm_zero])
    rw [LinearMap.mem_ker, hf, h₀, inner_zero_right]
  let g₀ : LinearMap.range B →ₗ[ℝ] ℝ :=
    ((LinearMap.ker B).liftQ f hk).comp B.quotKerEquivRange.symm.toLinearMap
  have hg₀ (c : I →₀ ℝ) (hc : B c ∈ LinearMap.range B) : g₀ ⟨B c, hc⟩ = ⟪o, A c⟫ := by
    change (LinearMap.ker B).liftQ f hk (B.quotKerEquivRange.symm ⟨B c, hc⟩) = _
    rw [LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply, hf]
  have hb (y : LinearMap.range B) : ‖g₀ y‖ ≤ ‖o‖ * ‖y‖ := by
    obtain ⟨c, hc⟩ := LinearMap.mem_range.mp y.2
    have hy : y = ⟨B c, LinearMap.mem_range_self B c⟩ := Subtype.ext hc.symm
    have hy' : ‖y‖ = ‖B c‖ := congrArg norm hc.symm
    rw [hy', hy, hg₀, ← hn]
    exact norm_inner_le_norm o (A c)
  obtain ⟨g, hge, hgn⟩ := exists_extension_norm_eq (LinearMap.range B) (g₀.mkContinuous ‖o‖ hb)
  refine ⟨(InnerProductSpace.toDual ℝ E).symm g, ?_, fun i => ?_⟩
  · rw [LinearIsometryEquiv.norm_map, hgn]
    exact g₀.mkContinuous_norm_le (norm_nonneg _) hb
  · have hi : B (Finsupp.single i 1) = b i := by simp [B]
    have hi' : A (Finsupp.single i 1) = a i := by simp [A]
    rw [InnerProductSpace.toDual_symm_apply, ← hi, ← hi',
      ← hg₀ _ (LinearMap.mem_range_self B _)]
    exact (hge ⟨_, LinearMap.mem_range_self B _⟩).symm

/-- The coefficients of (1 - x)^(-a). -/
def coefficient (a : ℝ) (n : ℕ) : ℝ := Ring.choose (a + n - 1) n

theorem coefficient_nonneg {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 ≤ coefficient a n := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer a n
  rw [Polynomial.ascPochhammer_smeval_eq_eval, nsmul_eq_mul, Ring.multichoose_eq] at h
  have hp := ascPochhammer_pos n a ha
  rw [← h] at hp
  exact (pos_of_mul_pos_right hp (Nat.cast_nonneg _)).le

theorem coefficient_sum (a : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n => coefficient a n * x ^ n) (1 / (1 - x) ^ a) := by
  unfold coefficient
  have h := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero a).hasSum (y := x)
    (by rw [← ENNReal.ofReal_one, Metric.eball_ofReal]; simpa using hx)
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] using h

private theorem sqrt_sq_mul {a x y : ℝ} (ha : 0 < a) (n : ℕ) :
    √(coefficient a n) * y ^ n * (√(coefficient a n) * x ^ n) =
      coefficient a n * (x * y) ^ n := by
  rw [mul_pow, mul_mul_mul_comm, Real.mul_self_sqrt (coefficient_nonneg ha n)]
  ring

private def model {a : ℝ} (ha : 0 < a) (x : Set.Ioo (0:ℝ) 1) : lp (fun _ : ℕ => ℝ) 2 :=
  ⟨fun n => √(coefficient a n) * x.val ^ n, by
    refine memℓp_gen ?_
    have hx : |x.val * x.val| < 1 := by
      rw [abs_mul_self]
      exact (mul_lt_of_lt_one_left x.2.1 x.2.2).trans x.2.2
    refine (coefficient_sum a hx).summable.congr fun n => ?_
    rw [← sqrt_sq_mul ha n, ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs, sq]⟩

private theorem model_inner {a : ℝ} (ha : 0 < a) (x y : Set.Ioo (0:ℝ) 1) :
    ⟪model ha x, model ha y⟫ = 1 / (1 - x.val * y.val) ^ a := by
  have hx : |x.val * y.val| < 1 := by
    rw [abs_of_pos (mul_pos x.2.1 y.2.1)]
    exact (mul_lt_of_lt_one_left y.2.1 x.2.2).trans y.2.2
  rw [lp.inner_eq_tsum, ← (coefficient_sum a hx).tsum_eq]
  refine tsum_congr fun n => ?_
  rw [← sqrt_sq_mul ha n]
  rfl

private theorem root_summable {a : ℝ} (ha : 0 < a) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    Summable fun n => √(coefficient a n) * r ^ n := by
  have h := ((summable_geometric_of_lt_one hr hr').add
    (coefficient_sum a (by rwa [abs_of_nonneg hr])).summable).mul_left (1/2)
  refine h.of_nonneg_of_le (fun n => by positivity) fun n => ?_
  have hs : √(coefficient a n) ≤ (1 + coefficient a n) / 2 := by
    have := Real.sq_sqrt (coefficient_nonneg ha n)
    nlinarith [sq_nonneg (√(coefficient a n) - 1)]
  calc
    _ ≤ (1 + coefficient a n) / 2 * r ^ n := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by ring

/-- A linear reading of the ray extends to every smaller complex disk. -/
theorem ray {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (hr' : r < 1) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (s : ℝ → H),
      (∀ x ∈ Set.Ioo (0:ℝ) 1, ∀ y ∈ Set.Ioo (0:ℝ) 1, ⟪s x, s y⟫ = 1 / (1 - x * y) ^ a) →
      ∀ o : H, ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 r) ∧
        (∀ z ∈ ball 0 r, ‖F z‖ ≤ C * ‖o‖) ∧
          ∀ t : ℝ, 0 < t → t < r → F t = (⟪o, s t⟫ : ℂ) := by
  have hs := root_summable ha hr.le hr'
  refine ⟨∑' n, √(coefficient a n) * r ^ n, tsum_nonneg fun n => by positivity, ?_⟩
  intro H _ _ s hg o
  obtain ⟨w, hw, he⟩ := transfer (fun x : Set.Ioo (0:ℝ) 1 => s x.val) (model ha)
    (fun x y => by rw [model_inner, hg _ x.2 _ y.2]) o
  let T := fun (n : ℕ) (z : ℂ) => ((w n * √(coefficient a n) : ℝ) : ℂ) * z ^ n
  have hT (n : ℕ) (z : ℂ) (hz : z ∈ ball 0 r) :
      ‖T n z‖ ≤ √(coefficient a n) * r ^ n * ‖o‖ := by
    have hz' := mem_ball_zero_iff.mp hz
    have hwn : |w n| ≤ ‖o‖ := (lp.norm_apply_le_norm two_ne_zero w n).trans hw
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ ≤ ‖o‖ * √(coefficient a n) * r ^ n := mul_le_mul
        (mul_le_mul_of_nonneg_right hwn (Real.sqrt_nonneg _))
        (pow_le_pow_left₀ (norm_nonneg _) hz'.le n) (by positivity) (by positivity)
      _ = _ := by ring
  have hs' := hs.mul_right ‖o‖
  refine ⟨fun z => ∑' n, T n z, ?_, fun z hz => ?_, fun t ht ht' => ?_⟩
  · exact Complex.differentiableOn_tsum_of_summable_norm hs'
      (fun n => (by fun_prop : Differentiable ℂ (T n)).differentiableOn) isOpen_ball hT
  · refine (tsum_of_norm_bounded hs'.hasSum fun n => hT n z hz).trans_eq ?_
    rw [tsum_mul_right]
  · have hi := he ⟨t, ht, ht'.trans hr'⟩
    dsimp only at hi
    rw [hi, lp.inner_eq_tsum, Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    have hm : ⟪w n, (model ha ⟨t, ht, ht'.trans hr'⟩) n⟫ = √(coefficient a n) * t ^ n * w n := rfl
    rw [hm]
    simp only [T]
    push_cast
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple
end
