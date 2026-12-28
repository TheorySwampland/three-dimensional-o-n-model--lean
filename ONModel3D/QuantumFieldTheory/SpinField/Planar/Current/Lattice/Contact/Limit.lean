module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact.Domination
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact.Riemann
import NonzeroQFT.AngularVolume

/-!
# The smeared limit with overlapping supports

The sampled tests converge at every position and vanish outside a fixed
ball. The nearest-neighbor weight is an integrable bound on that ball.
Dominated convergence gives S21 (2) for product tests, with the bond
integrals of the current test.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact

open Critical Critical.Interaction NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Stress (position)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing} {γ : ℝ}
  {F : LatticeFamily} {G : Mixed} {L : Insertion} {a : ℕ → Spacing} {i : Fin 3} {h : RealTest}
  {n : ℕ} {f : Fin n → SpinTest 2} {l : Fin n → Fin 2}

/-- The limiting integrand, summed over the colors of the spins. -/
def limitTerm (G : Mixed) (i : Fin 3) (h : RealTest) (f : Fin n → SpinTest 2)
    (X : Config 2 (n + 1)) : ℝ :=
  ∑ l : Fin n → Fin 2, h (X 0) * sample f l (Fin.tail X) * G (n + 1) (slots i l) X

theorem rounded_tendsto (ha : Vanishing a) (x : Point 2) :
    Tendsto (fun k => position (a k) (Collision.cell (a k) x)) atTop (𝓝 x) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun k => position_cell (a k) x) ha)

theorem sample_tendsto (ha : Vanishing a) (f : Fin n → SpinTest 2) (l : Fin n → Fin 2)
    (x : Config 2 n) :
    Tendsto (fun k => sample f l (position (a k) ∘ Collision.cell (a k) ∘ x)) atTop
      (𝓝 (sample f l x)) :=
  tendsto_finsetProd _ fun j _ =>
    (((EuclideanSpace.proj (𝕜 := ℝ) (l j)).continuous.comp (f j).continuous).tendsto (x j)).comp
      (rounded_tendsto ha (x j))

theorem term_tendsto (hG : HasLatticeCorrelations ν (observable z) G) (ha : Vanishing a)
    (i : Fin 3) (h : RealTest) (f : Fin n → SpinTest 2) {X : Config 2 (n + 1)}
    (hX : Function.Injective X) :
    Tendsto (fun k => term ν z (a k) i h f (Collision.cell (a k) ∘ X)) atTop
      (𝓝 (limitTerm G i h f X)) :=
  tendsto_finsetSum _ fun l _ => ((bondMean_tendsto ha i h (X 0)).mul
    (sample_tendsto ha f l (Fin.tail X))).mul (correlation_tendsto hG ha (slots i l) hX)

theorem sample_bound (hf : ∀ k, HasCompactSupport ⇑(f k)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (l : Fin n → Fin 2) (x : Config 2 n), |sample f l x| ≤ M := by
  choose B hB using fun k => (f k).continuous.bounded_above_of_compact_support (hf k)
  have h0 (k : Fin n) : 0 ≤ B k := (norm_nonneg _).trans (hB k 0)
  refine ⟨∏ k, B k, Finset.prod_nonneg fun k _ => h0 k, fun l x => ?_⟩
  rw [sample, Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun k _ =>
    (PiLp.norm_apply_le (f k (x k)) (l k)).trans (hB k _)

/-- All supports fit into one ball. -/
theorem support_bound (hh : HasCompactSupport ⇑h) (hf : ∀ k, HasCompactSupport ⇑(f k)) :
    ∃ R : ℝ, 0 ≤ R ∧ (∀ y ∈ tsupport ⇑h, ‖y‖ ≤ R) ∧ ∀ k, ∀ y ∈ tsupport ⇑(f k), ‖y‖ ≤ R := by
  obtain ⟨M, hM, hm⟩ := hh.isBounded.exists_pos_norm_le
  choose B hB hb using fun k => (hf k).isBounded.exists_pos_norm_le
  have hs : 0 ≤ ∑ k, B k := Finset.sum_nonneg fun k _ => (hB k).le
  refine ⟨M + ∑ k, B k, by linarith, fun y hy => (hm y hy).trans (by linarith),
    fun k y hy => (hb k y hy).trans ?_⟩
  linarith [Finset.single_le_sum (f := B) (fun k _ => (hB k).le) (Finset.mem_univ k)]

/-- Outside a slightly larger ball at least one sampled test vanishes. -/
theorem term_far {b : Spacing} {R : ℝ} (hR : ∀ y ∈ tsupport ⇑h, ‖y‖ ≤ R)
    (hf : ∀ k, ∀ y ∈ tsupport ⇑(f k), ‖y‖ ≤ R) (hb : b.val < 1) (h0 : 0 ≤ R)
    {X : Config 2 (n + 1)} (hX : R + 2 < ‖X‖) :
    term ν z b i h f (Collision.cell b ∘ X) = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, R + 2 < ‖X j‖ := by
    by_contra hn
    push Not at hn
    exact hX.not_ge ((pi_norm_le_iff_of_nonneg (by linarith)).mpr hn)
  have hp : R + 1 < ‖position b (Collision.cell b (X j))‖ := by
    have ht := norm_sub_norm_le (X j) (position b (Collision.cell b (X j)))
    rw [norm_sub_rev] at ht
    linarith [position_cell b (X j)]
  refine Finset.sum_eq_zero fun l _ => ?_
  revert hp
  refine Fin.cases (fun hp => ?_) (fun k hp => ?_) j
  · have he : bondMean b i h ((Collision.cell b ∘ X) 0) = 0 := by
      change b.val⁻¹ * bondAngle b i (Collision.cell b (X 0)) h = 0
      rw [bondAngle_far hR (lt_trans (by linarith) hp), mul_zero]
    rw [he, zero_mul, zero_mul]
  · have he : f k ((position b ∘ Fin.tail (Collision.cell b ∘ X)) k) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm => hp.not_ge ((hf k _ hm).trans (by linarith))
    rw [sample_eq_zero he, mul_zero, zero_mul]

/-- One integrable function bounds the integrands at all small spacings. -/
theorem term_dominated (hb : BondBound ν z γ) (hγ : 0 ≤ γ) (hγ' : γ < 3 / 4) (ha : Vanishing a)
    (i : Fin 3) (hh : HasCompactSupport ⇑h) (hf : ∀ k, HasCompactSupport ⇑(f k)) :
    ∃ B : Config 2 (n + 1) → ℝ, Integrable B ∧ ∀ᶠ k in atTop, ∀ᵐ X,
      ‖term ν z (a k) i h f (Collision.cell (a k) ∘ X)‖ ≤ B X := by
  obtain ⟨R, h0, hR, hr⟩ := support_bound hh hf
  obtain ⟨A, hA⟩ := h.continuous.bounded_above_of_compact_support hh
  obtain ⟨M, hM, hs⟩ := sample_bound hf
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  choose C hC using fun l : Fin n → Fin 2 => correlation_dominated hb hγ ha i l
    (c := fun k X => Collision.cell (a k) ∘ X) (fun k X j => position_cell (a k) (X j)) (R + 2)
  let D := Metric.closedBall (0 : Config 2 (n + 1)) (R + 2)
  let B := D.indicator fun X => (∑ l, A * M * C l) * weight (exponent γ n) X
  have hD : MeasurableSet D := Metric.isClosed_closedBall.measurableSet
  refine ⟨B, ?_, ?_⟩
  · exact (integrable_indicator_iff hD).mpr
      (((subcritical_exponent hγ hγ' n).integrableOn (isCompact_closedBall _ _)).const_mul _)
  filter_upwards [eventually_all.mpr hC, ha.eventually (gt_mem_nhds one_pos)] with k hk hk1
  filter_upwards [ae_injective_config (n + 1)] with X hi
  by_cases hX : X ∈ D
  · have hx : ‖X‖ ≤ R + 2 := mem_closedBall_zero_iff.mp hX
    rw [show B X = _ from Set.indicator_of_mem hX _, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [norm_mul, norm_mul, mul_assoc (A * M)]
    exact mul_le_mul (mul_le_mul (bondMean_le hA) (hs l _) (norm_nonneg _) hA0)
      (hk l X hx hi) (norm_nonneg _) (mul_nonneg hA0 hM)
  · rw [show B X = _ from Set.indicator_of_notMem hX _, term_far hR hr hk1 h0
      (lt_of_not_ge fun hle => hX (mem_closedBall_zero_iff.mpr hle)), norm_zero]

theorem measurable_term (b : Spacing) :
    Measurable fun X : Config 2 (n + 1) => term ν z b i h f (Collision.cell b ∘ X) :=
  (measurable_of_countable (term ν z b i h f)).comp (measurable_cells b)

theorem limitTerm_integrable (hb : BondBound ν z γ) (hγ : 0 ≤ γ) (hγ' : γ < 3 / 4)
    (hG : HasLatticeCorrelations ν (observable z) G) (ha : Vanishing a) (i : Fin 3)
    (hh : HasCompactSupport ⇑h) (hf : ∀ k, HasCompactSupport ⇑(f k)) :
    Integrable (limitTerm G i h f) := by
  obtain ⟨B, hB, hk⟩ := term_dominated (n := n) hb hγ hγ' ha i hh hf
  have ht : ∀ᵐ X, Tendsto (fun k => term ν z (a k) i h f (Collision.cell (a k) ∘ X)) atTop
      (𝓝 (limitTerm G i h f X)) :=
    (ae_injective_config (n + 1)).mono fun X hX => term_tendsto hG ha i h f hX
  obtain ⟨φ, hφ, hd⟩ := exists_seq_forall_of_frequently hk.frequently
  refine hB.mono' (aestronglyMeasurable_of_tendsto_ae atTop
    (fun k => (measurable_term (a k)).aestronglyMeasurable) ht) ?_
  filter_upwards [ht, ae_all_iff.mpr hd] with X hX hb'
  exact le_of_tendsto (hX.comp hφ).norm (Eventually.of_forall hb')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact
end
