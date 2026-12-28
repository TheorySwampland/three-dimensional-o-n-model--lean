module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Reading

/-!
# Sparse layers read the exponential field

For every small t there are finitely many cubes of half-size r inside the slab
of half-width t, where r is t up to a logarithm. They are far apart on their
own scale and symmetric about the plane 0. Along one sequence of spacings an
observable of the spins in these cubes replaces the exponential of the field,
in every bounded test at height at most 4 t, with an error of order the square
root of t in the square mean. The constants depend on the test only.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer

open MeasureTheory Filter
open QFTModel.ONModel3D.StatisticalMechanics PhaseDiagram
open QFTInfra.Foundation
open Critical Critical.Interaction Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open Stiffness.Markov (overlap)
open Stress (position)
open Stress.Fixed
open Current.Lattice.Unique (flip)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {Δ : ℝ} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}

/-- The number of layers is logarithmic in t. -/
theorem layer_count {t : ℝ} (ht : 0 < t) (h₁ : t < 1) :
    ∃ N : ℕ, 0 < N ∧ (99 / 100 : ℝ) ^ N ≤ t ^ 3 ∧ (N : ℝ) ≤ 301 * (1 + |Real.log t|) := by
  have hl : |Real.log t| = -Real.log t := abs_of_neg (Real.log_neg ht h₁)
  have h₀ := abs_nonneg (Real.log t)
  let N := ⌈300 * (1 + |Real.log t|)⌉₊
  have hN : 300 * (1 + |Real.log t|) ≤ N := Nat.le_ceil _
  refine ⟨N, Nat.ceil_pos.mpr (by positivity), ?_, ?_⟩
  · have he : (99 / 100 : ℝ) ≤ Real.exp (-1 / 100) := by
      refine le_trans (by norm_num) (Real.add_one_le_exp (-1 / 100 : ℝ))
    refine (pow_le_pow_left₀ (by norm_num) he N).trans ?_
    rw [← Real.exp_natCast_mul]
    nth_rewrite 1 [← Real.exp_log ht]
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.mpr ?_
    push_cast
    linarith only [hN, hl]
  · have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 300 * (1 + |Real.log t|))).le
    linarith only [this, h₀]

/-- A compact set on the right of the plane 0 has a positive distance from it. -/
theorem support_gap {f : SpinTest 2} (hf : HasCompactSupport ⇑f)
    (hs : tsupport ⇑f ⊆ {y | 0 < y 0}) : ∃ δ : ℝ, 0 < δ ∧ ∀ y, f y ≠ 0 → δ ≤ y 0 := by
  obtain ⟨δ, hδ, h⟩ := hf.isCompact.exists_forall_le' (f := fun y : Point 2 => y 0)
    (continuous_apply 0).continuousOn (a := 0) fun y hy => hs hy
  exact ⟨δ, hδ, fun y hy => h y (subset_tsupport _ (Function.mem_support.mpr hy))⟩

/-- The exponential field has bounded moments of order two and four. -/
theorem expField_moment (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) {f : SpinTest 2} (hf : HasCompactSupport ⇑f)
    {n : ℕ} (hn : 0 < n) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ a : Spacing in atBot,
      (∫ σ, expField hS z a f hf σ ^ n ∂ν.toMeasure) ≤ C := by
  obtain ⟨C, hC, hc⟩ := exponential_uniform hν hS h f hf (p := n) (Nat.cast_pos.mpr hn)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hc] with a ha
  refine le_trans (integral_mono_of_nonneg (.of_forall fun σ => ?_) ha.1
    (.of_forall fun σ => ?_)) ha.2
  · exact pow_nonneg (Real.exp_pos _).le n
  · dsimp only
    rw [expField_apply, ← Real.exp_natCast_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg n))

/-- Finitely many cubes in a thin slab determine the exponential field up to
an error of order the square root of the thickness. -/
theorem layers (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (f : SpinTest 2) (hf : HasCompactSupport ⇑f)
    (hs : tsupport ⇑f ⊆ {y | 0 < y 0}) :
    ∃ C t₀ : ℝ, 0 < C ∧ 0 < t₀ ∧ ∀ t, 0 < t → t < t₀ →
      ∃ (r : ℝ) (m : ℕ) (c : Fin m → Point 2) (e : Equiv.Perm (Fin m)) (a : ℕ → Spacing)
        (Q : ℕ → Observable),
        0 < r ∧ 5 * r ≤ t ∧ t ≤ C * r * (1 + |Real.log t|) ∧
        (∀ i, |c i 0| + 5 * r ≤ t) ∧ (∀ i j, i ≠ j → 10 * r ≤ ‖c i - c j‖) ∧
        (∀ i, c (e i) = Unique.flip 0 (c i)) ∧ Vanishing a ∧
        ∀ᶠ k in atTop, IsBoundedObservable (Q k) ∧
          DependsOn (Q k) {x | ∃ i, ‖position (a k) x - c i‖ ≤ r} ∧
          (∀ σ, Q k (σ ∘ axisReflection 0 0) = Q k σ) ∧
          (∫ σ, Q k σ ^ 4 ∂ν.toMeasure) ≤ C ∧
          ∀ X : Observable, IsBoundedObservable X →
            DependsOn X {x | position (a k) x 0 ≤ 4 * t} →
            |∫ σ, X σ * (Real.exp ((z (a k)).val * S (a k) σ f) - Q k σ) ∂ν.toMeasure| ≤
              C * √t * √(∫ σ, X σ ^ 2 ∂ν.toMeasure) := by
  obtain ⟨δ, hδ, hs'⟩ := support_gap hf hs
  obtain ⟨C₁, hC₁, h₁⟩ := scale_defect hν hS h hf hs'
  obtain ⟨C₂, hC₂, h₂⟩ := expField_moment hν hS h hf (n := 2) two_pos
  obtain ⟨C₄, hC₄, h₄⟩ := expField_moment hν hS h hf (n := 4) (by norm_num)
  let C₅ := 4 / δ * C₂ + C₁
  have hC₅ : 0 < C₅ := by positivity
  refine ⟨9030 + C₄ + √C₅, min 1 (min (δ / 4) (1 / (2 * C₁))), by positivity, by positivity,
    fun t ht hlt => ?_⟩
  have t₁ : t < 1 := hlt.trans_le (min_le_left _ _)
  have t₂ : 4 * t ≤ δ := by
    have := hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    linarith only [this]
  have t₃ : t * (2 * C₁) ≤ 1 := by
    have := (hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
    exact (le_div_iff₀ (by positivity)).mp this
  obtain ⟨N, hN, hp, hN'⟩ := layer_count ht t₁
  have hr := cubeSize_pos ht hN
  obtain ⟨m, hm⟩ := h₁ t N ht t₂ hN (by
    refine (mul_le_mul_of_nonneg_left hp hC₁.le).trans ?_
    have := mul_le_mul_of_nonneg_right t₃ (sq_nonneg t)
    linarith only [this])
  obtain ⟨s, hq⟩ := pigeon hm
  have hq' (k : ℕ) := (hq.and_eventually ((h₂.and h₄).and
    (eventually_le_atBot (⟨1 / ((k : ℝ) + 1), (by positivity : 0 < 1 / ((k : ℝ) + 1))⟩ : Spacing)))).exists
  choose a ha₁ ha₂ ha₃ using hq'
  choose Q hQ₁ hQ₂ hQ₃ hQ₄ hQ₅ using fun k => exists_reading hν hS hf hs' ht t₂ (ha₁ k)
  let E : Label N m ≃ Fin (Fintype.card (Label N m)) := Fintype.equivFin _
  let e₀ : Equiv.Perm (Label N m) := Equiv.prodCongr (Equiv.boolNot) (Equiv.refl _)
  refine ⟨cubeSize t N, Fintype.card (Label N m), center t s ∘ E.symm,
    (E.symm.trans e₀).trans E, a, Q, hr, ?_, ?_, fun i => center_near ht s _,
    fun i j hij => center_apart ht s fun he => hij (E.symm.injective he), fun i => ?_, ?_,
    .of_forall fun k => ⟨hQ₁ k, ?_, hQ₃ k, ?_, fun X hX hx => ?_⟩⟩
  · have e₁ := center_near ht s ((false, ⟨0, hN⟩, 0, 0) : Label N m)
    linarith only [e₁, abs_nonneg (center t s ((false, ⟨0, hN⟩, 0, 0) : Label N m) 0)]
  · have e₁ := cubeSize_mul (t := t) hN
    have e₂ := mul_le_mul_of_nonneg_left hN' (by positivity : 0 ≤ 30 * cubeSize t N)
    have e₃ : 0 ≤ (C₄ + √C₅) * (cubeSize t N * (1 + |Real.log t|)) := by positivity
    linarith only [e₁, e₂, e₃]
  · change center t s (E.symm (E (e₀ (E.symm i)))) = _
    rw [E.symm_apply_apply]
    exact center_flip s (E.symm i)
  · refine squeeze_zero (fun k => (a k).property.le) (fun k => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact ha₃ k
  · intro σ τ he
    refine hQ₂ k fun x ⟨i, hi⟩ => he x ⟨E i, ?_⟩
    simpa only [Function.comp_apply, E.symm_apply_apply] using hi
  · refine (hQ₄ k).trans ((ha₂ k).2.trans ?_)
    have := Real.sqrt_nonneg C₅
    linarith only [this]
  · refine (hQ₅ k X hX hx).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    have e₁ : 4 * t / δ * (∫ σ, expField hS z (a k) f hf σ ^ 2 ∂ν.toMeasure) + C₁ * t ≤ C₅ * t := by
      have := mul_le_mul_of_nonneg_left (ha₂ k).1 (by positivity : 0 ≤ 4 * t / δ)
      refine (add_le_add this le_rfl).trans_eq ?_
      simp only [C₅]
      ring
    refine (Real.sqrt_le_sqrt e₁).trans ?_
    rw [Real.sqrt_mul hC₅.le]
    exact mul_le_mul_of_nonneg_right (by linarith only [hC₄]) (Real.sqrt_nonneg t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer
end
