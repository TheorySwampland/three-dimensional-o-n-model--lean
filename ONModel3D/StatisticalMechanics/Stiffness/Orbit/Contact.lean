module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Cover
public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Variation
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.LatticeDrift

/-! The second variation of the half energy is a spatial average of the contact
density over the lower side. It concentrates at the contact coefficient times the
total square weight, continuity/orbit-score.md, (9). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open Filter MeasureTheory QFTInfra.Foundation
open PhaseDiagram (LatticeBond)
open PhaseDiagram.Infrared (Generator difference)
open Joint (Compact grad bondPoint bondWeight slope sampleNorm angle contactAt dot)
open QuantumFieldTheory.SpinField.OrderedPhase (Scale sampleConstant reflectionPositive_of_maximal)
open QuantumFieldTheory.SpinField.OrderedPhase.Wick (testMul testMul_apply)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β K : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N}

/-- The second variation concentrates at its mean, uniformly over tame angles. -/
theorem second_near (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T) (hK : 0 < K) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ r : Scale in atTop, ∀ (b : RealTest) (hb : HasCompactSupport (⇑b))
      (P : Finset LatticeBond), IsTame r b K →
        ∫ σ, (second β (Ward.generator T hT) P (angle r b hb) (angle r b hb) σ +
          Ward.contact β ν T T 0 * shareSquare r b P) ^ 2 ∂ν.toMeasure ≤ ε := by
  classical
  have hr := reflectionPositive_of_maximal hβ hν.stationary hν.gibbs hν.length
  choose B hB hd using fun i : Fin 3 =>
    Joint.dependsOn_response (β := β) (T := T) (0 : SpinSpace N) (some i)
  choose A hA h using fun i => Joint.weighted_sq_le hr (contactAt β T i) (hB i) (hd i)
    (show 0 < ε / (18 * K ^ 2) by positivity)
  have h1 : Tendsto (fun r => 3 * ∑ i, A i * (K * tick r) ^ 2 * K) atTop (𝓝 0) := by
    have h2 := (tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) =>
      (((tendsto_tick.const_mul K).pow 2).const_mul (A i)).mul_const K).const_mul 3
    simpa using h2
  filter_upwards [h1.eventually (eventually_le_nhds (half_pos hε))] with r hr1 b hb P ht
  let w (p : LatticeBond) : ℝ := if p ∈ P then share p * bondWeight r (slope r b) p ^ 2 else 0
  let S := P.image Prod.fst
  have w0 (p : LatticeBond) : 0 ≤ w p := by
    simp only [w]
    split_ifs
    · exact mul_nonneg (share_nonneg p) (sq_nonneg _)
    · exact le_rfl
  have w1 (p : LatticeBond) : |w p| ≤ (K * tick r) ^ 2 := by
    rw [abs_of_nonneg (w0 p)]
    simp only [w]
    split_ifs
    · refine (mul_le_of_le_one_left (sq_nonneg _) (share_le_one p)).trans ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (ht.single p) 2
    · exact sq_nonneg _
  have sum_eq (F : LatticeBond → ℝ) : ∑ p ∈ P, share p * bondWeight r (slope r b) p ^ 2 * F p =
      ∑ i, ∑ x ∈ S, w (x, i) * F (x, i) := by
    rw [← Finset.sum_product_right' S Finset.univ fun x i => w (x, i) * F (x, i)]
    rw [← Finset.sum_subset (s₁ := P) (fun p hp => Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ hp, Finset.mem_univ _⟩) fun p _ hp => by simp [w, hp]]
    exact Finset.sum_congr rfl fun p hp => by simp [w, hp]
  have w2 (i : Fin 3) : ∑ x ∈ S, |w (x, i)| ≤ K := by
    have h2 := sum_eq fun _ => 1
    simp only [mul_one] at h2
    have h3 : ∑ p ∈ P, share p * bondWeight r (slope r b) p ^ 2 ≤ K :=
      (Finset.sum_le_sum fun p _ => mul_le_of_le_one_left (sq_nonneg _) (share_le_one p)).trans
        (ht.square P)
    rw [h2] at h3
    simp only [abs_of_nonneg (w0 _)]
    exact (Finset.single_le_sum (f := fun i => ∑ x ∈ S, w (x, i))
      (fun j _ => Finset.sum_nonneg fun x _ => w0 _) (Finset.mem_univ i)).trans h3
  let m := Ward.contact β ν T T 0
  let D (i : Fin 3) (σ : SpinConfiguration N) : ℝ :=
    ∑ x ∈ S, w (x, i) * (contactAt β T i (fun z => σ (x + z)) - ∫ τ, contactAt β T i τ ∂ν.toMeasure)
  have hm (i : Fin 3) : ∫ τ, contactAt (N := N) β T i τ ∂ν.toMeasure = m := by
    change _ = Ward.contact β ν T T 0
    rw [Joint.contact_eq hβ hν T 0 i]
    exact integral_const_mul _ _
  have hD (σ : SpinConfiguration N) : second β (Ward.generator T hT) P (angle r b hb)
      (angle r b hb) σ + m * shareSquare r b P = -∑ i, D i σ := by
    have h2 : second β (Ward.generator T hT) P (angle r b hb) (angle r b hb) σ =
        -∑ p ∈ P, share p * bondWeight r (slope r b) p ^ 2 *
          contactAt β T p.2 (fun z => σ (p.1 + z)) := by
      rw [second, bondTotal, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [next, next, difference_angle, slopeSign, slopeSign]
      change _ * ⟪T (σ p.1).val, T (σ (p.1 + Pi.single p.2 1)).val⟫_ℝ = -(_ *
        (β * ⟪T (σ (p.1 + 0)).val, T (σ (p.1 + Pi.single p.2 1)).val⟫_ℝ))
      rw [add_zero]
      norm_num
      ring
    have h3 := sum_eq fun p => contactAt β T p.2 fun z => σ (p.1 + z)
    have h4 := sum_eq fun _ => 1
    simp only [mul_one] at h4
    rw [h2, h3, shareSquare, h4]
    simp only [D, hm, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  have hc (i : Fin 3) : Continuous (D i) := continuous_finsetSum _ fun x _ => continuous_const.mul
    (((contactAt β T i).continuous.comp (by fun_prop)).sub continuous_const)
  have h5 (i : Fin 3) : ∫ σ, D i σ ^ 2 ∂ν.toMeasure ≤
      ε / 18 + A i * (K * tick r) ^ 2 * K := by
    refine (h i S (fun x => w (x, i)) ((K * tick r) ^ 2) fun x => w1 _).trans (add_le_add ?_ ?_)
    · have h6 := pow_le_pow_left₀ (Finset.sum_nonneg fun x _ => abs_nonneg _) (w2 i) 2
      refine (mul_le_mul_of_nonneg_left h6 (by positivity)).trans (le_of_eq ?_)
      field_simp
    · exact mul_le_mul_of_nonneg_left (w2 i) (mul_nonneg (hA i) (sq_nonneg _))
  simp only [show Ward.contact β ν T T 0 = m from rfl, hD, neg_sq]
  have h7 : ∫ σ, (∑ i, D i σ) ^ 2 ∂ν.toMeasure ≤ ∫ σ, 3 * ∑ i, D i σ ^ 2 ∂ν.toMeasure := by
    refine integral_mono (Turn.integrable_continuous (by fun_prop))
      (Turn.integrable_continuous (by fun_prop)) fun σ => ?_
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => D i σ)
  have hj (i : Fin 3) : Integrable (fun σ => D i σ ^ 2) ν.toMeasure :=
    Turn.integrable_continuous ((hc i).pow 2)
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hj i] at h7
  have h8 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h5 i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h8
  push_cast at h8
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
