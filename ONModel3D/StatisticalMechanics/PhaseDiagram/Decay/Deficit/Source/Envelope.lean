module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Sum
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul

/-! A centred reading of finitely many amplitudes with Lipschitz constants has at most twice
the even moments of the sum of the amplitudes with these constants, positive/distant.md
and cascade/tree.md. Two copies and the positive correlation of increasing functions
give it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source

open MeasureTheory PhaseDiagram
open QuantumFieldTheory.SpinField.OrderedPhase.Radial hiding average

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {J : Type} {z : J → Site}

/-- The square lengths of the plane at finitely many sites. -/
def lengths (i j : Fin N) (z : J → Site) (σ : SpinConfiguration N) (a : J) : ℝ :=
  (σ (z a)).val i ^ 2 + (σ (z a)).val j ^ 2

@[fun_prop] theorem continuous_lengths (i j : Fin N) (z : J → Site) : Continuous (lengths i j z) :=
  continuous_pi fun a =>
    ((continuous_component (z a) i).pow 2).add ((continuous_component (z a) j).pow 2)

theorem lengths_mem (hij : i ≠ j) (σ : SpinConfiguration N) :
    lengths i j z σ ∈ Set.Icc (0 : J → ℝ) 1 := by
  refine ⟨fun a => add_nonneg (sq_nonneg _) (sq_nonneg _), fun a => ?_⟩
  have h := Finset.sum_le_univ_sum_of_nonneg (s := ({i, j} : Finset (Fin N)))
    (f := fun k => (σ (z a)).val k ^ 2) fun k => sq_nonneg _
  rwa [Finset.sum_pair hij, square_sum] at h

variable [Fintype J]

/-- Positive correlation of increasing functions of the square lengths. -/
theorem state_association (h : Setting β ν i j) {F G : (J → ℝ) → ℝ} (cF : Continuous F)
    (cG : Continuous G) (mF : MonotoneOn F (Set.Icc 0 1)) (mG : MonotoneOn G (Set.Icc 0 1)) :
    (∫ σ, F (lengths i j z σ) ∂ν.toMeasure) * (∫ σ, G (lengths i j z σ) ∂ν.toMeasure) ≤
      ∫ σ, F (lengths i j z σ) * G (lengths i j z σ) ∂ν.toMeasure := by
  obtain ⟨A, k, D, -, hD⟩ := Stiffness.Slab.exists_planar h.lower h.upper h.ne
  have hA (s : Spin N) : proj A s s = s.val i ^ 2 + s.val j ^ 2 := by
    rw [← D.left, hD]
    change s.val i * s.val i + s.val j * s.val j = _
    ring
  have h1 : Positive ν.toMeasure 1 (fun σ => F (lengths i j z σ)) (fun σ => G (lengths i j z σ)) := by
    refine Positive.of_tendsto (Growth.Chain.torus_limit h.state) continuous_one (by fun_prop)
      (by fun_prop) (.of_forall fun n => ?_)
    refine (positive_map_iff _ (continuous_extendPeriod N _) continuous_one (by fun_prop)
      (by fun_prop)).mpr ?_
    obtain ⟨c, hd⟩ := torus_density (N := N) D (dyadicProjection n) h.state.pos.le
    have h2 := hd.associated (fun a => dyadicProjection n (z a)) (fun _ _ => 1)
      (fun _ => continuous_const) (fun _ _ _ => one_pos) F G cF cG mF mG
    simp only [Finset.prod_const_one] at h2
    have h3 (η : PeriodicConfig N (DyadicTorus n)) :
        values (fun s => proj A s s) (fun a => dyadicProjection n (z a)) η =
          lengths i j z (extendPeriod (dyadicProjection n) η) := funext fun a => hA _
    simp only [Function.comp_def, h3] at h2
    exact h2
  simpa only [Positive, Pi.one_apply, one_mul, integral_const, probReal_univ, one_smul] using h1

/-- The mixed powers of the differences of two copies. -/
theorem copy_nonneg (h : Setting β ν i j) {F G : (J → ℝ) → ℝ} (cF : Continuous F)
    (cG : Continuous G) (mF : MonotoneOn F (Set.Icc 0 1)) (mG : MonotoneOn G (Set.Icc 0 1))
    {a b : ℕ} (hab : Even (a + b)) :
    0 ≤ ∫ τ, ∫ σ, (F (lengths i j z σ) - F (lengths i j z τ)) ^ a *
      (G (lengths i j z σ) - G (lengths i j z τ)) ^ b ∂ν.toMeasure ∂ν.toMeasure := by
  rcases Nat.even_or_odd a with ha | ha
  · have hb : Even b := (Nat.even_add.mp hab).mp ha
    exact integral_nonneg fun τ => integral_nonneg fun σ => mul_nonneg (ha.pow_nonneg _) (hb.pow_nonneg _)
  have hb : Odd b := Nat.not_even_iff_odd.mp fun hb =>
    (Nat.not_even_iff_odd.mpr ha) ((Nat.even_add.mp hab).mpr hb)
  have hi {H : SpinConfiguration N → ℝ} (hH : Continuous H) : Integrable H ν.toMeasure :=
    integrable ν hH
  let φ (H : (J → ℝ) → ℝ) (m : ℕ) (u : J → ℝ) : ℝ :=
    -∫ σ, (H (lengths i j z σ) - H u) ^ m ∂ν.toMeasure
  have cφ {H : (J → ℝ) → ℝ} (cH : Continuous H) (m : ℕ) : Continuous (φ H m) := by
    refine Continuous.neg ?_
    simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
      (μ := ν.toMeasure) (f := fun u σ => (H (lengths i j z σ) - H u) ^ m)
      (by fun_prop) isCompact_univ
  have mφ {H : (J → ℝ) → ℝ} (cH : Continuous H) (mH : MonotoneOn H (Set.Icc 0 1)) {m : ℕ}
      (hm : Odd m) : MonotoneOn (φ H m) (Set.Icc 0 1) := fun u hu w hw huw =>
    neg_le_neg (integral_mono (hi (by fun_prop)) (hi (by fun_prop)) fun σ =>
      hm.strictMono_pow.monotone (sub_le_sub_left (mH hu hw huw) _))
  have zφ {H : (J → ℝ) → ℝ} (cH : Continuous H) {m : ℕ} (hm : Odd m) :
      ∫ τ, φ H m (lengths i j z τ) ∂ν.toMeasure = 0 := by
    have cI : Continuous fun p : SpinConfiguration N × SpinConfiguration N =>
        (H (lengths i j z p.2) - H (lengths i j z p.1)) ^ m := by fun_prop
    have h1 := integral_integral_swap (μ := ν.toMeasure) (ν := ν.toMeasure)
      (f := fun τ σ => (H (lengths i j z σ) - H (lengths i j z τ)) ^ m)
      (cI.integrable_of_hasCompactSupport (.of_compactSpace _))
    have h2 : ∫ τ, ∫ σ, (H (lengths i j z τ) - H (lengths i j z σ)) ^ m ∂ν.toMeasure ∂ν.toMeasure =
        -∫ τ, ∫ σ, (H (lengths i j z σ) - H (lengths i j z τ)) ^ m ∂ν.toMeasure ∂ν.toMeasure := by
      rw [← integral_neg]
      refine integral_congr_ae (.of_forall fun τ => ?_)
      beta_reduce
      rw [← integral_neg]
      exact integral_congr_ae (.of_forall fun σ => by
        beta_reduce
        rw [← hm.neg_pow, neg_sub])
    rw [h2] at h1
    simp only [φ, integral_neg]
    linarith
  have h1 := state_association (z := z) h (cφ cF a) (cφ cG b) (mφ cF mF ha) (mφ cG mG hb)
  rw [zφ cF ha, zero_mul] at h1
  refine h1.trans (integral_mono (hi ((cφ cF a).comp (continuous_lengths i j z) |>.mul
    ((cφ cG b).comp (continuous_lengths i j z)))) (hi ?_) fun τ => ?_)
  · simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
      (μ := ν.toMeasure) (f := fun τ σ => (F (lengths i j z σ) - F (lengths i j z τ)) ^ a *
        (G (lengths i j z σ) - G (lengths i j z τ)) ^ b) (by fun_prop) isCompact_univ
  · have h2 := state_association (z := z) h (F := fun u => (F u - F (lengths i j z τ)) ^ a)
      (G := fun u => (G u - G (lengths i j z τ)) ^ b) (by fun_prop) (by fun_prop)
      (fun u hu w hw huw => ha.strictMono_pow.monotone (sub_le_sub_right (mF hu hw huw) _))
      fun u hu w hw huw => hb.strictMono_pow.monotone (sub_le_sub_right (mG hu hw huw) _)
    simpa only [φ, neg_mul_neg] using h2

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source
end
