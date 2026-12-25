module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Definition
public import Mathlib.Analysis.MeanInequalities

/-! Keeping one position while all others are averaged, summable/duration.md (5).
A translation invariant nonnegative function of several positions is averaged over
common translations, and the resulting product of box sums is bounded by Hölder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration

open MeasureTheory

section Average

variable {A : Type} [Fintype A] [DecidableEq A] {T : (A → Site) → ℝ} {I V Q : Finset Site}

private theorem fiber_le (hT : ∀ p, 0 ≤ T p) (hs : ∀ w p, T (fun a => p a + w) = T p)
    (hQ : ∀ x ∈ I, ∀ w ∈ V, x + w ∈ Q) (c : A) (y : Site) :
    (V.card : ℝ) * ∑ p ∈ Fintype.piFinset (fun _ : A => I) with p c = y, T p ≤
      ∑ p ∈ Fintype.piFinset (fun _ : A => Q), T p := by
  let S := (Fintype.piFinset fun _ : A => I).filter fun p => p c = y
  let f := fun q : Site × (A → Site) => fun a => q.2 a + q.1
  have he : (V.card : ℝ) * ∑ p ∈ S, T p = ∑ q ∈ V ×ˢ S, T (f q) := by
    rw [Finset.sum_product, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun p _ => (hs w p).symm
  have hi : Set.InjOn f (V ×ˢ S : Finset _) := by
    rintro ⟨w, p⟩ hp ⟨v, q⟩ hq h
    have h₁ := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
    have h₂ := (Finset.mem_filter.mp (Finset.mem_product.mp hq).2).2
    have hw : w = v := by
      have h₃ : p c + w = q c + v := congrFun h c
      rw [show p c = y from h₁, show q c = y from h₂] at h₃
      exact add_left_cancel h₃
    subst hw
    refine Prod.ext rfl (funext fun a => ?_)
    exact add_right_cancel (congrFun h a)
  change (V.card : ℝ) * ∑ p ∈ S, T p ≤ _
  rw [he, ← Finset.sum_image hi]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => hT p
  intro p hp
  obtain ⟨⟨w, q⟩, hq, rfl⟩ := Finset.mem_image.mp hp
  have hm := Finset.mem_product.mp hq
  exact Fintype.mem_piFinset.mpr fun a =>
    hQ _ (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hm.2).1 a) _ hm.1

theorem average_le (hT : ∀ p, 0 ≤ T p) (hs : ∀ w p, T (fun a => p a + w) = T p)
    (hQ : ∀ x ∈ I, ∀ w ∈ V, x + w ∈ Q) (c : A) {φ : Site → ℝ} (hφ : ∀ x ∈ I, 0 ≤ φ x) :
    (V.card : ℝ) * ∑ p ∈ Fintype.piFinset (fun _ : A => I), φ (p c) * T p ≤
      (∑ y ∈ I, φ y) * ∑ p ∈ Fintype.piFinset (fun _ : A => Q), T p := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Fintype.piFinset fun _ : A => I) (t := I)
    (g := fun p => p c) fun p hp => Fintype.mem_piFinset.mp hp c, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun y hy => ?_
  have he : ∑ p ∈ Fintype.piFinset (fun _ : A => I) with p c = y, φ (p c) * T p =
      φ y * ∑ p ∈ Fintype.piFinset (fun _ : A => I) with p c = y, T p := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
  rw [he, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (fiber_le hT hs hQ c y) (hφ y hy)

end Average

/-- Hölder for a finite product with one common exponent. -/
theorem integral_prod_le {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] [Nonempty A]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {G : A → Ω → ℝ} {X : A → ℝ}
    (hG : ∀ a ω, 0 ≤ G a ω) (hX : ∀ a, 0 < X a)
    (hi : ∀ a, Integrable (fun ω => G a ω ^ Fintype.card A) μ)
    (hp : Integrable (fun ω => ∏ a, G a ω) μ)
    (h : ∀ a, ∫ ω, G a ω ^ Fintype.card A ∂μ ≤ X a ^ Fintype.card A) :
    ∫ ω, ∏ a, G a ω ∂μ ≤ ∏ a, X a := by
  set n := Fintype.card A with hn
  have hn0 : n ≠ 0 := Fintype.card_ne_zero
  have hP : 0 < ∏ a, X a := Finset.prod_pos fun a _ => hX a
  have hpt (ω : Ω) : ∏ a, G a ω ≤
      (∏ a, X a) * ∑ a, (n : ℝ)⁻¹ * (G a ω ^ n / X a ^ n) := by
    have hg := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : A => (n : ℝ)⁻¹)
      (fun a => (G a ω / X a) ^ n) (fun _ _ => by positivity)
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn0)])
      (fun a _ => pow_nonneg (div_nonneg (hG a ω) (hX a).le) _)
    have he : ∏ a, ((G a ω / X a) ^ n) ^ (n : ℝ)⁻¹ = (∏ a, G a ω) / ∏ a, X a := by
      rw [← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun a _ =>
        Real.pow_rpow_inv_natCast (div_nonneg (hG a ω) (hX a).le) hn0
    rw [he, div_le_iff₀' hP] at hg
    simpa only [div_pow] using hg
  have hb (a : A) : Integrable (fun ω => (n : ℝ)⁻¹ * (G a ω ^ n / X a ^ n)) μ :=
    ((hi a).div_const _).const_mul _
  refine (integral_mono hp ((integrable_finsetSum _ fun a _ => hb a).const_mul _) hpt).trans ?_
  rw [integral_const_mul, integral_finsetSum _ fun a _ => hb a]
  refine mul_le_of_le_one_right hP.le ?_
  calc
    ∑ a, ∫ ω, (n : ℝ)⁻¹ * (G a ω ^ n / X a ^ n) ∂μ ≤ ∑ _a : A, (n : ℝ)⁻¹ := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [integral_const_mul, integral_div]
      exact mul_le_of_le_one_right (by positivity)
        ((div_le_one (pow_pos (hX a) _)).mpr (h a))
    _ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn0)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration
end
