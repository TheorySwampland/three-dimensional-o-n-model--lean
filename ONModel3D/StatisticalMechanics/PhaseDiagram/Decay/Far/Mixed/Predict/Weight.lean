module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.Predict.Read

/-! Strong prediction in each real colour and its consequence for bounded tests
which are small in mean square. The fourth moment is required only for the
Laplace window at a fixed multiple of the inner scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed

open Filter Finset MeasureTheory
open Duration (Window window windowed continuous_window)
open Threshold (BoundaryState)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

open Ratio (wave against)
open Constant (sight comp comp_re continuous_comp)
open Combine (IsShell)

/-- Recover the difference of two real predictions from a bound on all complex
readings of the observed box. -/
theorem projection_le {k l : Fin N} {m : ℕ} {r ε : ℝ} {V W : Window} (hε : 0 < ε)
    (hU : ∀ U : SpinConfiguration N → ℂ, Continuous U →
      (∀ σ τ, Set.EqOn σ τ (box (2 ^ m) : Set Site) → U σ = U τ) →
      |against k l ν U W - r * against k l ν U V| ≤ √ε * √(2 ^ m * square ν U)) :
    ∫ σ, (predict ν (2 ^ m) W k σ - r * predict ν (2 ^ m) V k σ) ^ 2 ∂ν.toMeasure ≤
      ε * 2 ^ m := by
  let G (σ : SpinConfiguration N) := window k l W σ - (r : ℂ) * window k l V σ
  have hG : Continuous G := (continuous_window k l W).sub
    (continuous_const.mul (continuous_window k l V))
  have h2 : MemLp G 2 ν.toMeasure := hG.memLp_of_hasCompactSupport (.of_compactSpace _)
  let Z := ν.toMeasure[G | sight N (2 ^ m)]
  have hz : MemLp Z 2 ν.toMeasure := h2.condExp one_le_two
  have h1 : ∫ σ, ‖Z σ‖ ^ 2 ∂ν.toMeasure ≤ (√ε * √(2 ^ m)) ^ 2 := by
    refine condExp_le (continuous_look _).measurable h2 (by positivity) fun g hg _ => ?_
    have hgc : Continuous fun σ : SpinConfiguration N => g (look (2 ^ m) σ) :=
      hg.comp (continuous_look _)
    have h3 := hU _ hgc fun σ τ he => by
      congr 1
      exact funext fun x => he x.2
    unfold G
    rw [Constant.against_combine hgc]
    refine (le_abs_self _).trans (h3.trans_eq ?_)
    rw [Real.sqrt_mul (by positivity), mul_assoc]
    rfl
  have ir (f : Window) : Integrable (comp f k) ν.toMeasure :=
    (continuous_comp _ k).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he : (fun σ => predict ν (2 ^ m) W k σ - r * predict ν (2 ^ m) V k σ) =ᵐ[ν.toMeasure]
      fun σ => (Z σ).re := by
    have a1 := condExp_sub (m := sight N (2 ^ m)) (ir W) ((ir V).const_mul r)
    have a2 := condExp_smul (μ := ν.toMeasure) r (comp V k) (sight N (2 ^ m))
    have a3 := Complex.reCLM.comp_condExp_comm (m := sight N (2 ^ m)) (h2.integrable one_le_two)
    have a4 : comp W k - (fun σ => r * comp V k σ) = Complex.reCLM ∘ G := by
      funext σ
      simp only [Pi.sub_apply, Function.comp_apply, Complex.reCLM_apply, G]
      rw [comp_re _ k l, comp_re _ k l, Complex.sub_re, Complex.re_ofReal_mul]
    rw [a4] at a1
    filter_upwards [a1, a2, a3] with σ b1 b2 b3
    have b := b3.trans b1
    have b2' : (ν.toMeasure[fun σ => r * comp V k σ | sight N (2 ^ m)]) σ =
        r * (ν.toMeasure[comp V k | sight N (2 ^ m)]) σ := b2
    rw [Pi.sub_apply, b2'] at b
    exact b.symm
  rw [mul_pow, Real.sq_sqrt hε.le, Real.sq_sqrt (by positivity)] at h1
  refine le_trans ?_ h1
  refine integral_mono_of_nonneg (.of_forall fun σ => sq_nonneg _)
    (hz.integrable_norm_pow two_ne_zero) ?_
  filter_upwards [he] with σ hσ
  rw [hσ, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _

/-- The prediction constant and the choice of large scales work for all colours. -/
theorem shell_prediction (hN : 2 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) (C : ℝ) : ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ ε : ℝ, 0 < ε → ∃ M m₀ : ℕ,
      ∀ m ≥ m₀, ∀ n ≥ m + M, ∀ W, IsShell i j ν (1 / 16) (1 / 8) C (2 ^ n) W →
        ∀ k : Fin N, ∃ r : ℝ, |r| ≤ Λ ∧
          ∫ σ, (predict ν (2 ^ m) W k σ - r * predict ν (2 ^ m) (wave (m + 4)) k σ) ^ 2
            ∂ν.toMeasure ≤ ε * 2 ^ m := by
  choose o ho using Constant.exists_other hN
  choose Λ hΛ hp using fun k => fixed_reading hN h hij (ho k) hq C
  refine ⟨∑ k, Λ k, sum_nonneg fun k _ => (hΛ k).le, fun ε hε => ?_⟩
  choose M a ha using fun k => hp k √ε (Real.sqrt_pos.mpr hε)
  refine ⟨∑ k, M k, ∑ k, a k, fun m hm n hn W hW k => ?_⟩
  have h1 : M k ≤ ∑ k, M k := single_le_sum (f := M) (fun _ _ => Nat.zero_le _) (mem_univ k)
  have h2 : a k ≤ ∑ k, a k := single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ k)
  obtain ⟨r, hr, hu⟩ := ha k m (by omega) n (by omega) W hW
  exact ⟨r, hr.trans (single_le_sum (f := Λ) (fun k _ => (hΛ k).le) (mem_univ k)),
    projection_le hε hu⟩

/-- Uniform smallness after multiplying the bounded test by the two squared predictions. -/
theorem shell_weight (hN : 2 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ M m₀ : ℕ, ∀ m ≥ m₀, ∀ n ≥ m + M, ∀ W,
      IsShell i j ν (1 / 16) (1 / 8) C (2 ^ n) W → ∀ F : SpinConfiguration N → ℝ,
      Continuous F → (∫ σ, F σ ^ 2 ∂ν.toMeasure) ≤ δ ^ 2 → ∀ k : Fin N,
        ∫ σ, min 1 |F σ| * (predict ν (2 ^ m) W k σ ^ 2 + predict ν (2 ^ m) W k σ ^ 2)
          ∂ν.toMeasure ≤ ε * 2 ^ m := by
  obtain ⟨Λ, hΛ, hp⟩ := shell_prediction hN h hij hq C
  obtain ⟨K, hK, hf⟩ := Constant.predict_fourth hN h
  obtain ⟨M, m₀, hM⟩ := hp (ε / 8) (by positivity)
  let δ := ε / (128 * Λ ^ 2 * K + 1)
  have hd : 0 < δ := by positivity
  have hd1 : 128 * Λ ^ 2 * K * δ ≤ ε := by
    have h1 : (128 * Λ ^ 2 * K + 1) * δ = ε := mul_div_cancel₀ ε (by positivity)
    linarith
  refine ⟨δ, hd, M, m₀, fun m hm n hn W hW F hF h2 k => ?_⟩
  obtain ⟨r, hr, hb⟩ := hM m hm n hn W hW k
  obtain ⟨hi, hu⟩ := Constant.weight_predict hF hr hd (by positivity) h2
    (hf (2 ^ m) (m + 4) k) hb
  simp only [mul_add]
  rw [integral_add hi hi]
  rw [pow_add] at hu
  linarith [mul_le_mul_of_nonneg_right hd1 (by positivity : (0:ℝ) ≤ 2 ^ m)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed
end
