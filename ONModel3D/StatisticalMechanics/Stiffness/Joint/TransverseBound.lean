module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.TransverseForm

/-! The twist kernel acts on conserved tables with small increments as the constant
`ρ`. The Fourier integrand is bounded by the defect of the symbol, which is small at
small momenta, and large momenta are paid by the increments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint.Transverse

open MeasureTheory Ward
open scoped ComplexConjugate

variable {N : ℕ+} {β ρ : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N}

/-- The square sum of all increments of a vector table. -/
def slopeTotal (A : Weight) : ℝ := ∑ i, ∑ l, mass (increment (A i) l)

/-- The weight which bounds the defect of the symbol. -/
def cost (ε M : ℝ) (k : Momentum) : ℝ := ε + M * ∑ l, (1 - Real.cos (k l))

theorem continuous_cost (ε M : ℝ) : Continuous (cost ε M) := by
  unfold cost
  fun_prop

theorem integral_series_cost (a : Site →₀ ℝ) (ε M : ℝ) :
    (∫ k in zone, ‖series a k‖ ^ 2 * cost ε M k) =
      (2 * Real.pi) ^ 3 * (ε * mass a + M / 2 * ∑ l, mass (increment a l)) := by
  have he (k : Momentum) : ‖series a k‖ ^ 2 * cost ε M k =
      ε * ‖series a k‖ ^ 2 + M * ∑ l, ‖series a k‖ ^ 2 * (1 - Real.cos (k l)) := by
    rw [cost, ← Finset.mul_sum]
    ring
  have h0 : IntegrableOn (fun k => ‖series a k‖ ^ 2) zone := by
    simpa only [mul_one] using integrableOn_series_sq a (g := fun _ => 1) continuous_const
  have hl (l : Fin 3) : IntegrableOn (fun k => ‖series a k‖ ^ 2 * (1 - Real.cos (k l))) zone :=
    integrableOn_series_sq a (by fun_prop)
  simp only [he]
  rw [integral_add (h0.const_mul ε) ((integrable_finsetSum _ fun l _ => hl l).const_mul M),
    integral_const_mul, integral_const_mul, integral_finsetSum _ fun l _ => hl l,
    integral_series_sq]
  simp only [integral_series_cos, ← Finset.mul_sum, ← Finset.sum_div]
  ring

theorem norm_integrand_le {F : Fin 3 → Fin 3 → Momentum → ℂ} (A B : Weight) {k : Momentum} {c : ℝ}
    (hF : ∀ i j, ‖defect ρ (F i j) i j k‖ ≤ c) : ‖integrand ρ F A B k‖ ≤
      3 / 2 * ((∑ i, ‖series (A i) k‖ ^ 2 * c) + ∑ i, ‖series (B i) k‖ ^ 2 * c) := by
  have hc : 0 ≤ c := (norm_nonneg _).trans (hF 0 0)
  have h (i j : Fin 3) : ‖conj (halfPhase i k * series (A i) k) *
      (halfPhase j k * series (B j) k) * defect ρ (F i j) i j k‖ ≤
        (‖series (A i) k‖ ^ 2 * c + ‖series (B j) k‖ ^ 2 * c) / 2 := by
    rw [norm_mul, norm_mul, RCLike.norm_conj, norm_mul, norm_mul, norm_halfPhase, norm_halfPhase,
      one_mul, one_mul]
    refine (mul_le_mul_of_nonneg_left (hF i j) (by positivity)).trans ?_
    nlinarith only [mul_nonneg (sq_nonneg (‖series (A i) k‖ - ‖series (B j) k‖)) hc]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ => h i j)).trans_eq ?_)
  simp only [Fin.sum_univ_three]
  ring

theorem integral_integrand {F : Fin 3 → Fin 3 → Momentum → ℂ}
    (hF : ∀ i j, HasSymbol (twist β ν T T i j) (midpoint i j) (F i j)) {A : Weight} (B : Weight)
    (hA : IsConserved A) : (∫ k in zone, integrand ρ F A B k) =
      (2 * (Real.pi : ℂ)) ^ 3 * ((twistPair β ν T A B - ρ * weightPair A B : ℝ) : ℂ) := by
  have hr (i j : Fin 3) := reads_of_symbol (hF i j)
  have hi (i j : Fin 3) : IntegrableOn (fun k => conj (series (A i) k) * series (B j) k *
      (phase (midpoint i j) k * F i j k)) zone := by
    have hc : Continuous fun k => conj (series (A i) k) * series (B j) k :=
      (Complex.continuous_conj.comp (continuous_series _)).mul (continuous_series _)
    obtain ⟨C, hC⟩ := Vanish.isCompact_zone.exists_bound_of_continuousOn hc.continuousOn
    exact Integrable.bdd_mul (c := C) (hr i j).integrable hc.aestronglyMeasurable
      ((ae_restrict_mem Vanish.measurableSet_zone).mono hC)
  have hj (i : Fin 3) : IntegrableOn (fun k => conj (series (A i) k) * series (B i) k) zone :=
    ((Complex.continuous_conj.comp (continuous_series _)).mul
      (continuous_series _)).continuousOn.integrableOn_compact Vanish.isCompact_zone
  simp only [integrand_eq B hA]
  rw [integral_sub (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j)
    ((integrable_finsetSum _ fun i _ => hj i).const_mul _), integral_const_mul,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j,
    integral_finsetSum _ fun i _ => hj i]
  simp only [integral_series_one]
  rw [Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => hi i j).trans
    (Finset.sum_congr rfl fun j _ => integral_series (hr i j) (A i) (B j))]
  simp only [← Finset.mul_sum, ← Complex.ofReal_sum, twistPair, weightPair]
  push_cast
  ring

/-- On conserved tables the twist form is `ρ` times the inner product, up to a small
part of the masses and a multiple of the increments. -/
theorem exists_form_bound (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T)
    (hρ : HasResponse β ν T T ρ) {ε : ℝ} (hε : 0 < ε) : ∃ M : ℝ, 0 ≤ M ∧ ∀ A B : Weight,
      IsConserved A → |twistPair β ν T A B - ρ * weightPair A B| ≤
        ε * (total A + total B) + M * (slopeTotal A + slopeTotal B) := by
  obtain ⟨F, hF, h⟩ := exists_symbols hβ hν hT hρ
  obtain ⟨M, hM, H⟩ := h (2 / 3 * ε) (by positivity)
  refine ⟨3 / 4 * M, by positivity, fun A B hA => ?_⟩
  let g (k : Momentum) : ℝ := 3 / 2 * ((∑ i, ‖series (A i) k‖ ^ 2 * cost (2 / 3 * ε) M k) +
    ∑ i, ‖series (B i) k‖ ^ 2 * cost (2 / 3 * ε) M k)
  have hs (C : Weight) : IntegrableOn (fun k => ∑ i, ‖series (C i) k‖ ^ 2 * cost (2 / 3 * ε) M k)
      zone := integrable_finsetSum _ fun i _ => integrableOn_series_sq (C i) (continuous_cost _ _)
  have hq (C : Weight) : (∫ k in zone, ∑ i, ‖series (C i) k‖ ^ 2 * cost (2 / 3 * ε) M k) =
      (2 * Real.pi) ^ 3 * (2 / 3 * ε * total C + M / 2 * slopeTotal C) := by
    rw [integral_finsetSum _ fun i _ => integrableOn_series_sq (C i) (continuous_cost _ _)]
    simp only [integral_series_cost, ← Finset.mul_sum, Finset.sum_add_distrib, total, slopeTotal]
  have hb : ‖∫ k in zone, integrand ρ F A B k‖ ≤ ∫ k in zone, g k := by
    refine norm_integral_le_of_norm_le (((hs A).add (hs B)).const_mul (3 / 2)) ?_
    filter_upwards [ae_restrict_mem Vanish.measurableSet_zone,
      ae_restrict_of_ae (Measure.ae_ne volume (0 : Momentum))] with k hk h0
    exact norm_integrand_le A B fun i j => H i j k hk h0
  have hg : (∫ k in zone, g k) = (2 * Real.pi) ^ 3 * (ε * (total A + total B) +
      3 / 4 * M * (slopeTotal A + slopeTotal B)) := by
    dsimp only [g]
    rw [integral_const_mul, integral_add (hs A) (hs B), hq, hq]
    ring
  have hp : ‖(2 * (Real.pi : ℂ)) ^ 3‖ = (2 * Real.pi) ^ 3 := by
    rw [norm_pow, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [integral_integrand hF B hA, norm_mul, hp, Complex.norm_real, Real.norm_eq_abs, hg] at hb
  exact le_of_mul_le_mul_left hb (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint.Transverse
end
