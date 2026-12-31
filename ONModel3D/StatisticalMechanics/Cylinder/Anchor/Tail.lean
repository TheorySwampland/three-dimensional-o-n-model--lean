module

public import ONModel3D.StatisticalMechanics.Cylinder.Anchor.Fold
public import ONModel3D.StatisticalMechanics.Cylinder.Quadratic.Definition
import Mathlib.Tactic

/-! An exponential error at scale n for the quadratic harmonic gives
the corresponding error for the diagonal. The tilt is proportional to
n⁻², so the exceptional block costs at most its given exponential rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Anchor

open Function MeasureTheory FixedCenter.Large FixedCenter.Four.Pair Stiffness
open QuantumFieldTheory.SpinField.Critical.Activation (abs_coord_le)

variable {V : Type} [Fintype V] [DecidableEq V] {J : V → V → ℝ} {h : ℝ}
    {f g : (V → ℝ) → ℝ}

section Probability

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ} {q c C n : ℝ}

theorem split (hY : Continuous Y) (hy : ∀ ω, -(n^3) ≤ Y ω)
    (q : ℝ) {t : ℝ} (ht : 0 < t) :
    (∫ ω, Real.exp (-t * Y ω) ∂μ) ≤ Real.exp (-t * (q*n^3)) +
      μ.real {ω | Y ω ≤ q*n^3} * Real.exp (t*n^3) := by
  let E := {ω | Y ω ≤ q*n^3}
  have he : MeasurableSet E := measurableSet_le hY.measurable measurable_const
  have hi := (hY.const_mul (-t)).rexp.integrable_of_hasCompactSupport (μ := μ)
    (.of_compactSpace _)
  have hj := (integrable_const (μ := μ) (Real.exp (t*n^3))).indicator he
  have hh (ω) : Real.exp (-t * Y ω) ≤ Real.exp (-t * (q*n^3)) +
      E.indicator (fun _ => Real.exp (t*n^3)) ω := by
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]
      refine (Real.exp_le_exp.mpr ?_).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
      simpa using mul_le_mul_of_nonpos_left (hy ω) (neg_nonpos.mpr ht.le)
    rw [Set.indicator_of_notMem hω,add_zero]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_of_not_ge hω) (neg_nonpos.mpr ht.le))
  have hc := integrable_const (μ := μ) (Real.exp (-t * (q*n^3)))
  refine (integral_mono hi (hc.add hj) hh).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add hc hj,integral_const,probReal_univ,one_smul,integral_indicator he,
    setIntegral_const,smul_eq_mul]

theorem tail (hX : Continuous X) (hY : Continuous Y) (hy : ∀ ω, -(n^3) ≤ Y ω)
    (h : ∀ t : ℝ, (∫ ω, Real.exp (-t*X ω) ∂μ) ≤ ∫ ω, Real.exp (-t*Y ω) ∂μ)
    (hq : 0 < q) (hc : 0 < c) (hn : 0 < n)
    (hu : μ.real {ω | Y ω ≤ q*n^3} ≤ C * Real.exp (-c*n)) :
    μ.real {ω | X ω < q/2*n^3} ≤ (1+C) * Real.exp (-(c/(q+1)*q/2)*n) := by
  let d := c/(q+1)
  let t := d / n^2
  have hd : 0 < d := by unfold d; positivity
  have ht : 0 < t := by unfold t; positivity
  have hi := (hX.const_mul (-t)).rexp.integrable_of_hasCompactSupport (μ := μ)
    (.of_compactSpace _)
  have hm := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => (Real.exp_pos _).le)
    hi (Real.exp (-t*(q/2*n^3)))
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-t*(q/2*n^3)))
  refine (mul_le_mul_of_nonneg_left (measureReal_mono (fun ω hω => Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (le_of_lt hω) (neg_nonpos.mpr ht.le))))
    (Real.exp_pos _).le).trans (hm.trans ((h t).trans ((split hY hy q ht).trans ?_)))
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le)).trans_eq ?_
  have h₁ : -c*n + t*n^3 = -t * (q*n^3) := by
    unfold t d
    field_simp
    ring
  have h₂ : -t*(q/2*n^3) + -(c/(q+1)*q/2)*n = -t*(q*n^3) := by
    unfold t d
    field_simp
    ring
  rw [mul_assoc C,← Real.exp_add,h₁,mul_left_comm (Real.exp _),← Real.exp_add,h₂]
  ring

end Probability

variable {N : ℕ+} {j : Fin N} {β C c q : ℝ} {n : ℕ} [AddCommGroup V]

theorem diagonal_tail (hN : 2 ≤ N.val) (hj : j ≠ 0) (hβ : 0 ≤ β)
    (p : Site →+ V) (h : ℝ) (s : Finset V) (hs : s.card ≤ n^3)
    (hq : 0 < q) (hc : 0 < c) (hn : 0 < n)
    (hu : (Ghost.law N β p h).real {σ | (∑ v ∈ s, Quadratic.Q j (σ v)) ≤ q*(n:ℝ)^3} ≤
      C * Real.exp (-c*n)) :
    (Ghost.law N β p h).real {σ | (∑ v ∈ s, Sign.conduct β p h σ v v) < q/2*(n:ℝ)^3} ≤
      (1+C) * Real.exp (-(c/(q+1)*q/2)*n) := by
  let Y (σ : V → Spin N) := square s (read 0 σ) - square s (read j σ)
  have he (σ) : (∑ v ∈ s, Quadratic.Q j (σ v)) = Y σ := by
    simp only [Quadratic.Q,Finset.sum_sub_distrib]
    rfl
  have hy (σ) : -((n:ℝ)^3) ≤ Y σ := by
    have hb : square s (read j σ) ≤ (n:ℝ)^3 := by
      refine (Finset.sum_le_card_nsmul _ _ 1 (fun v _ => ?_)).trans ?_
      · have hv : |read j σ v| ≤ 1 := abs_coord_le j (σ v)
        simpa using pow_le_pow_left₀ (abs_nonneg _) hv 2
      rw [nsmul_eq_mul,mul_one]
      exact_mod_cast hs
    exact (neg_le_neg hb).trans (neg_le_sub_iff_le_add.mpr
      (by linarith [show 0 ≤ square s (read 0 σ) from Finset.sum_nonneg fun _ _ => sq_nonneg _]))
  simp only [he] at hu
  exact tail (continuous_finsetSum _ fun v _ => Sign.continuous_conduct v v)
    ((((smooth_square _).continuous.comp (continuous_read _))).sub
      ((smooth_square _).continuous.comp (continuous_read _))) hy
    (law_compare hN hj hβ p s h) hq hc (Nat.cast_pos.mpr hn) hu

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Anchor
end
