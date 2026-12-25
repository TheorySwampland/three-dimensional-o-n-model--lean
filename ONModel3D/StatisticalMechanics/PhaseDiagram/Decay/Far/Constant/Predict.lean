module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant.Look
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant.Moment
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Late

/-! The prediction of a part of a far Laplace window from a box is a bounded multiple of the
prediction of the first Laplace window outside the box, up to a small error in mean square,
arrival/project.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant

open Finset Filter MeasureTheory
open Duration (Window window continuous_window)
open Ratio (wave against rest rest_tendsto interval_le_rest)
open scoped ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

/-- The events of a box. -/
abbrev sight (N : ℕ+) (r : ℕ) : MeasurableSpace (SpinConfiguration N) :=
  MeasurableSpace.comap (look r) inferInstance

theorem against_combine {U : SpinConfiguration N → ℂ} (hU : Continuous U) (v w : Window) (l : ℝ) :
    ∫ σ, (U σ * conj (window i j v σ - (l : ℂ) * window i j w σ)).re ∂ν.toMeasure =
      against i j ν U v - l * against i j ν U w := by
  have hi (w : Window) : Integrable (fun σ => (U σ * conj (window i j w σ)).re) ν.toMeasure :=
    (Complex.continuous_re.comp (hU.mul (Complex.continuous_conj.comp
      (continuous_window i j w)))).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [against, against, ← integral_const_mul, ← integral_sub (hi v) ((hi w).const_mul l)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [map_sub, map_mul, Complex.conj_ofReal, mul_sub, Complex.sub_re, mul_left_comm,
    Complex.re_ofReal_mul]

theorem prediction (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) : ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ ε : ℝ, 0 < ε → ∃ M m₀ : ℕ, ∀ m ≥ m₀,
      ∀ n ≥ m + M, ∀ s : Bool, ∃ l : ℝ, |l| ≤ Λ ∧
        ∫ σ, (predict ν (2 ^ m) (half s n) i σ - l * predict ν (2 ^ m) (wave (m + 4)) i σ) ^ 2
          ∂ν.toMeasure ≤ ε * 2 ^ m := by
  obtain ⟨Λ, hΛ, hread⟩ := half_reading hN h hij hq
  obtain ⟨μ, K, h0, hs, hK, hpred⟩ := exists_prediction h hij
  refine ⟨Λ, hΛ, fun ε hε => ?_⟩
  obtain ⟨M, m₀, hM⟩ := hread (√(ε / 4)) (Real.sqrt_pos.mpr (by positivity))
  have ht : ∀ᶠ m : ℕ in atTop, rest μ (m + 4) < ε / (4 * (Λ ^ 2 * K + 1)) :=
    ((rest_tendsto μ).comp (tendsto_add_atTop_nat 4)).eventually (gt_mem_nhds (by positivity))
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp ht
  refine ⟨M + 4, m₀ + m₁, fun m hm n hn s => ?_⟩
  obtain ⟨l, hl, hU⟩ := hM m (by omega) n (by omega) s
  refine ⟨l, hl, ?_⟩
  let G (σ : SpinConfiguration N) : ℂ := window i j (half s n) σ - (l : ℂ) * window i j (wave n) σ
  let D (σ : SpinConfiguration N) : ℂ := window i j (wave n) σ - window i j (wave (m + 4)) σ
  have hG : Continuous G := (continuous_window i j _).sub
    (continuous_const.mul (continuous_window i j _))
  have hD : Continuous D := (continuous_window i j _).sub (continuous_window i j _)
  have ic {F : SpinConfiguration N → ℂ} (hF : Continuous F) : Integrable F ν.toMeasure :=
    hF.integrable_of_hasCompactSupport (.of_compactSpace _)
  have ir {F : SpinConfiguration N → ℝ} (hF : Continuous F) : Integrable F ν.toMeasure :=
    hF.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h1 : ∫ σ, ‖(ν.toMeasure[G | sight N (2 ^ m)]) σ‖ ^ 2 ∂ν.toMeasure ≤ (√(ε / 4) * √(2 ^ m)) ^ 2 := by
    refine condExp_le (continuous_look _).measurable
      (hG.memLp_of_hasCompactSupport (.of_compactSpace _)) (by positivity) fun g hg _ => ?_
    have hgc : Continuous fun σ : SpinConfiguration N => g (look (2 ^ m) σ) :=
      hg.comp (continuous_look _)
    have h2 := hU _ hgc fun σ τ he => by
      congr 1
      exact funext fun x => he x.2
    rw [against_combine hgc]
    refine (le_abs_self _).trans (h2.trans_eq ?_)
    rw [Real.sqrt_mul (by positivity), mul_assoc]
    rfl
  have h2 := hpred m (m + 4) n le_rfl (by omega)
  have h3 := interval_le_rest h0 hs (m + 4) n
  have h4 := hm₁ m (by omega)
  -- the difference of the predictions as the real part of one conditional expectation
  have e1 : (fun σ => predict ν (2 ^ m) (half s n) i σ -
      l * predict ν (2 ^ m) (wave (m + 4)) i σ) =ᵐ[ν.toMeasure]
        fun σ => ((ν.toMeasure[G | sight N (2 ^ m)]) σ + (l : ℂ) * (ν.toMeasure[D | sight N (2 ^ m)]) σ).re := by
    have a1 := condExp_sub (m := sight N (2 ^ m)) (ir (continuous_comp (half s n) i))
      ((ir (continuous_comp (wave (m + 4)) i)).const_mul l)
    have a2 := condExp_smul (μ := ν.toMeasure) l (comp (wave (m + 4)) i) (sight N (2 ^ m))
    have a3 := Complex.reCLM.comp_condExp_comm (m := sight N (2 ^ m)) (ic (hG.add (continuous_const (y := (l : ℂ)).mul hD)))
    have a4 := condExp_add (m := sight N (2 ^ m)) (ic hG) (ic (continuous_const (y := (l : ℂ)).mul hD))
    have a5 := condExp_smul (μ := ν.toMeasure) (l : ℂ) D (sight N (2 ^ m))
    have a6 : comp (half s n) i - (fun σ => l * comp (wave (m + 4)) i σ) =
        Complex.reCLM ∘ (G + fun σ => (l : ℂ) * D σ) := by
      funext σ
      simp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply, Complex.reCLM_apply, G, D]
      rw [comp_re _ i j, comp_re _ i j, ← Complex.re_ofReal_mul, ← Complex.sub_re]
      congr 1; ring
    rw [a6] at a1
    filter_upwards [a1, a2, a3, a4, a5] with σ b1 b2 b3 b4 b5
    have b1' := b3.trans b1
    simp only [Function.comp_apply, Pi.sub_apply, Complex.reCLM_apply] at b1'
    rw [b4, Pi.add_apply] at b1'
    simp only [Pi.smul_apply, smul_eq_mul] at b2 b5
    have b5' : (ν.toMeasure[(fun _ => (l : ℂ)) * D | sight N (2 ^ m)]) σ = (l : ℂ) * (ν.toMeasure[D | sight N (2 ^ m)]) σ := b5
    have b2' : (ν.toMeasure[fun σ => l * comp (wave (m + 4)) i σ | sight N (2 ^ m)]) σ =
        l * (ν.toMeasure[comp (wave (m + 4)) i | sight N (2 ^ m)]) σ := b2
    rw [b5', b2'] at b1'
    exact b1'.symm
  have hL2 {F : SpinConfiguration N → ℂ} (hF : Continuous F) :
      Integrable (fun σ => ‖(ν.toMeasure[F | sight N (2 ^ m)]) σ‖ ^ 2) ν.toMeasure := by
    have : MemLp (ν.toMeasure[F | sight N (2 ^ m)]) 2 ν.toMeasure :=
      (hF.memLp_of_hasCompactSupport (.of_compactSpace _)).condExp one_le_two
    exact this.integrable_norm_pow two_ne_zero
  calc _ = ∫ σ, ((ν.toMeasure[G | sight N (2 ^ m)]) σ + (l : ℂ) * (ν.toMeasure[D | sight N (2 ^ m)]) σ).re ^ 2 ∂ν.toMeasure :=
        integral_congr_ae (e1.mono fun σ hσ => by dsimp only at hσ ⊢; rw [hσ])
    _ ≤ ∫ σ, (2 * ‖(ν.toMeasure[G | sight N (2 ^ m)]) σ‖ ^ 2 + 2 * Λ ^ 2 * ‖(ν.toMeasure[D | sight N (2 ^ m)]) σ‖ ^ 2)
          ∂ν.toMeasure := by
        refine integral_mono_of_nonneg (.of_forall fun σ => sq_nonneg _)
          (((hL2 hG).const_mul 2).add ((hL2 hD).const_mul (2 * Λ ^ 2))) (.of_forall fun σ => ?_)
        dsimp only
        have b1 := Complex.abs_re_le_norm ((ν.toMeasure[G | sight N (2 ^ m)]) σ + (l : ℂ) * (ν.toMeasure[D | sight N (2 ^ m)]) σ)
        have b2 := norm_add_le ((ν.toMeasure[G | sight N (2 ^ m)]) σ) ((l : ℂ) * (ν.toMeasure[D | sight N (2 ^ m)]) σ)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at b2
        have b3 := mul_le_mul_of_nonneg_right hl (norm_nonneg ((ν.toMeasure[D | sight N (2 ^ m)]) σ))
        have b4 := pow_le_pow_left₀ (abs_nonneg _) (b1.trans (b2.trans (add_le_add_right b3 _))) 2
        rw [sq_abs] at b4
        nlinarith [sq_nonneg (‖(ν.toMeasure[G | sight N (2 ^ m)]) σ‖ - Λ * ‖(ν.toMeasure[D | sight N (2 ^ m)]) σ‖)]
    _ = 2 * ∫ σ, ‖(ν.toMeasure[G | sight N (2 ^ m)]) σ‖ ^ 2 ∂ν.toMeasure +
          2 * Λ ^ 2 * ∫ σ, ‖(ν.toMeasure[D | sight N (2 ^ m)]) σ‖ ^ 2 ∂ν.toMeasure := by
        rw [integral_add ((hL2 hG).const_mul 2) ((hL2 hD).const_mul (2 * Λ ^ 2)), integral_const_mul,
          integral_const_mul]
    _ ≤ 2 * (ε / 4 * 2 ^ m) + 2 * Λ ^ 2 * (K * 2 ^ m * (ε / (4 * (Λ ^ 2 * K + 1)))) := by
        refine add_le_add (mul_le_mul_of_nonneg_left (h1.trans_eq ?_) zero_le_two)
          (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left (h3.trans h4.le)
            (by positivity))) (by positivity))
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    _ ≤ _ := by
        have e : 2 * Λ ^ 2 * (K * 2 ^ m * (ε / (4 * (Λ ^ 2 * K + 1)))) =
            ε * 2 ^ m / 2 * (Λ ^ 2 * K / (Λ ^ 2 * K + 1)) := by field_simp; ring
        have e2 : Λ ^ 2 * K / (Λ ^ 2 * K + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        rw [e]
        have := mul_le_mul_of_nonneg_left e2 (by positivity : 0 ≤ ε * 2 ^ m / 2)
        linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant
end
