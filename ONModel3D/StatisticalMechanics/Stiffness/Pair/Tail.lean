module

public import ONModel3D.StatisticalMechanics.Stiffness.Pair.Far
import Mathlib.Tactic.Linarith

/-! The balanced potential paired with the quadrant derivatives far from the source.
The bound is a negative power of the distance, uniformly in the width of the band,
continuity/stiffness.md, section 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair

open Filter MeasureTheory
open Color (shade)
open QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact (sample)
open Cut (extent inset band)
open Mark (Axes)
open Strip (balanced ring HasBalance)
open Walk (speed)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {F : ℕ → SpinConfiguration N → ℝ} {ℓ : RealTest → ℝ} {K : Site → SpinConfiguration N → ℝ}
  {w : ℝ → ℕ → Finset Site → ℝ} {C : ℝ} {D V : ℝ → ℕ → Site → SpinConfiguration N → ℝ}
  {n L : ℕ} {c d₀ : ℝ} {g : RealTest}

/-- The sum over the dyadic rings outside a radius. -/
theorem sum_rings_le {δ : ℝ} (hδ : 0 < δ) {r : ℝ} (hr : 0 < r) (J : Finset ℕ) :
    ∑ j ∈ J, (r * 2 ^ j) ^ (-δ) ≤ r ^ (-δ) * (1 - (2:ℝ) ^ (-δ))⁻¹ := by
  have hq0 : (0:ℝ) ≤ (2:ℝ) ^ (-δ) := by positivity
  have hq1 : (2:ℝ) ^ (-δ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hδ)
  have e (j : ℕ) : (r * 2 ^ j) ^ (-δ) = r ^ (-δ) * ((2:ℝ) ^ (-δ)) ^ j := by
    rw [Real.mul_rpow hr.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two, mul_comm (j:ℝ)]
  simp only [e, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← tsum_geometric_of_lt_one hq0 hq1]
  exact (summable_geometric_of_lt_one hq0 hq1).sum_le_tsum _ fun j _ => pow_nonneg hq0 j

/-- The velocity times the balanced potential. -/
def stream (β : ℝ) (E : Axes N) (n : ℕ) (c d₀ : ℝ) (L R : ℕ) (g : RealTest) (x : Site)
    (η : SpinConfiguration N) : ℝ := speed β E x η * balanced β E n c d₀ L R (sample R g) x η

theorem measurable_stream (hβ : 0 ≤ β) (hb : HasBalance β E ν n c d₀ L) (R : ℕ) (x : Site) :
    Measurable (stream β E n c d₀ L R g x) :=
  (Walk.measurable_speed hβ E x).mul (hb.measurable R _ x)

theorem abs_stream_le (hβ : 0 ≤ β) (R : ℕ) (x : Site) (η : SpinConfiguration N) :
    |stream β E n c d₀ L R g x η| ≤ |balanced β E n c d₀ L R (sample R g) x η| := by
  rw [stream, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_speed hβ E x η)

/-- The pairing outside a macroscopic cube. -/
theorem Cuts.tail_le (hc : Cuts β E ν F ℓ K w C D V) (hβ : 0 ≤ β) (ht : IsTranslationInvariant ν)
    (hb : HasBalance β E ν n c d₀ L) (hg : ∀ x, |g x| ≤ 1) : ∃ C₄ δ l₀ : ℝ, 0 ≤ C₄ ∧ 0 < δ ∧ 1 ≤ l₀ ∧
      ∀ ε ∈ Set.Ioo (0:ℝ) (1/4), ∀ r : ℝ, l₀ ≤ r → ∀ θ : ℝ, 0 < θ → ∀ᶠ R : ℕ in atTop,
        ∀ Z : Finset Site, (∀ x ∈ Z, r * R ≤ dist x 0) →
          ∑ x ∈ Z, ∫ η, |stream β E n c d₀ L R g x η * D ε R x η| ∂(shade E ν).toMeasure ≤
            (C₄ * r ^ (-δ) + θ) * (R:ℝ) ^ (1/2 : ℝ) := by
  classical
  obtain ⟨δ, l₀, hδ, hl₀, hslab⟩ := hb.slab
  obtain ⟨C₁, hC₁⟩ := hslab fun p => ∫ η, K 0 η ^ p ∂(shade E ν).toMeasure
  obtain ⟨m₂, hm₂⟩ := hb.moment 2
  let q := (1 - (2:ℝ) ^ (-δ))⁻¹
  have hq : 0 ≤ q := inv_nonneg.mpr (sub_nonneg.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hδ)).le)
  have hC0 := hc.nonneg
  let B := 12 * C * max C₁ 0 * q
  have hB : 0 ≤ B := by positivity
  refine ⟨√B, δ / 2, l₀, Real.sqrt_nonneg _, half_pos hδ, hl₀, fun ε hε r hr θ hθ => ?_⟩
  have hε0 := hε.1
  have hr0 : 0 < r := zero_lt_one.trans_le (hl₀.trans hr)
  let m := √(max m₂ 0)
  have hsmall : ∀ᶠ R : ℕ in atTop, m ≤ θ * (R:ℝ) ^ (1/2 : ℝ) :=
    (((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop hθ).eventually_ge_atTop m
  filter_upwards [hC₁ (2 * ε) (by positivity) (by linarith [hε.2]), eventually_extent,
    eventually_ge_atTop 1, eventually_ge_atTop ⌈1 / ε⌉₊, hsmall,
    isFlux_of_budget hc.weight hc.nonneg hε0 (hc.budget ε hε),
    isOff_of_budget (hc.budget ε hε) 1] with R h1 h2 hR hRε h3 h4 h5 Z hZ
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  have hR1 : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hg' (x : Site) : |sample R g x| ≤ 1 := hg _
  let u := stream β E n c d₀ L R g
  have hum (x : Site) : Measurable (u x) := measurable_stream hβ hb R x
  obtain ⟨b, hbb⟩ := hb.bounded R (sample R g)
  have hub (x : Site) (η : SpinConfiguration N) : |u x η| ≤ b := (abs_stream_le hβ R x η).trans (hbb x η)
  have hinset : (inset ε R : ℝ) ≤ 2 * ε * R := by
    have h6 : 1 ≤ ε * R := by
      have h7 : 1 / ε ≤ R := (Nat.le_ceil _).trans (by exact_mod_cast hRε)
      rwa [div_le_iff₀' hε0] at h7
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ ε * R)).le
    rw [inset]
    linarith
  let p (x : Site) : Prop := x ∈ band (extent R) (inset ε R)
  have hw (x : Site) := (weight_fourth hc.weight ht x
    (MemLp.of_bound (hum x).aestronglyMeasurable b (ae_of_all _ (hub x)))).1
  rw [← Finset.sum_filter_add_sum_filter_not Z p, add_mul]
  refine add_le_add ?_ ?_
  · let J := (Finset.range (extent R + 1)).filter fun j => r * 2 ^ j * R ≤ extent R
    let G (z : Fin 6 × ℕ) : Finset Site :=
      ring (r * 2 ^ z.2) (2 * ε) R (face (extent R) z.1).1 (face (extent R) z.1).2
    let a (x : Site) := ∫ η, (K x η * u x η) ^ 2 ∂(shade E ν).toMeasure
    have hcover : ∑ x ∈ Z.filter p, a x ≤ ∑ z ∈ Finset.univ ×ˢ J, ∑ x ∈ G z, a x := by
      refine sum_cover_le _ _ _ (fun x => integral_nonneg fun η => sq_nonneg _) fun x hx => ?_
      obtain ⟨hxZ, hxb⟩ := Finset.mem_filter.mp hx
      obtain ⟨f, j, hj, hxj⟩ := exists_ring hR hr0 hinset hxb (hZ x hxZ)
      refine ⟨(f, j), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨?_, hj⟩⟩, hxj⟩
      have h6 : (2:ℝ) ^ j ≤ extent R := by
        refine le_trans ?_ hj
        have h7 : (1:ℝ) ≤ r := hl₀.trans hr
        calc (2:ℝ) ^ j = 1 * 2 ^ j * 1 := by ring
          _ ≤ r * 2 ^ j * R := by gcongr
      have h8 : j < 2 ^ j := Nat.lt_two_pow_self
      have h9 : 2 ^ j ≤ extent R := by exact_mod_cast h6
      exact Finset.mem_range.mpr (by omega)
    have hring (z : Fin 6 × ℕ) (hz : z ∈ Finset.univ ×ˢ J) :
        ∑ x ∈ G z, a x ≤ max C₁ 0 * (2 * ε) * (r * 2 ^ z.2) ^ (-δ) * (R:ℝ) ^ 3 := by
      have h6 := (Finset.mem_filter.mp (Finset.mem_product.mp hz).2).2
      have h7 : l₀ ≤ r * 2 ^ z.2 := hr.trans (le_mul_of_one_le_right hr0.le (one_le_pow₀ one_le_two))
      have h8 := h1 (sample R g) hg' (r * 2 ^ z.2) h7 (h2 _ h6) (face (extent R) z.1).1
        (face (extent R) z.1).2 K fun x p => by
          have h9 (η : SpinConfiguration N) : |K x η| = K x η :=
            abs_of_nonneg (zero_le_one.trans (hc.weight.one_le x η))
          simp only [h9]
          exact ⟨(hc.weight.integrable_pow ht x p).1, (hc.weight.integrable_pow ht x p).2.le⟩
      rw [div_le_iff₀ (by positivity)] at h8
      have h10 (x : Site) : a x = ∫ η, K x η ^ 2 * speed β E x η ^ 2 *
          balanced β E n c d₀ L R (sample R g) x η ^ 2 ∂(shade E ν).toMeasure := by
        refine integral_congr_ae (ae_of_all _ fun η => ?_)
        simp only [u, stream]
        ring
      simp only [h10]
      refine h8.trans ?_
      gcongr
      exact le_max_left _ _
    have hsum : ∑ x ∈ Z.filter p, a x ≤ 12 * max C₁ 0 * ε * (r ^ (-δ) * q) * (R:ℝ) ^ 3 := by
      refine hcover.trans ((Finset.sum_le_sum hring).trans ?_)
      rw [Finset.sum_product]
      dsimp only
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.sum_mul, ← Finset.mul_sum]
      have h6 := sum_rings_le hδ hr0 J
      have h7 : (0:ℝ) ≤ 6 * (max C₁ 0 * (2 * ε)) * (R:ℝ) ^ 3 := by positivity
      have h8 := mul_le_mul_of_nonneg_left h6 h7
      push_cast
      calc _ = 6 * (max C₁ 0 * (2 * ε)) * (R:ℝ) ^ 3 * ∑ j ∈ J, (r * 2 ^ j) ^ (-δ) := by ring
        _ ≤ _ := h8
        _ = _ := by ring
    have h6 := (h4.pair_le (Z := Z.filter p) (u := u) hc.weight (div_nonneg hC0 hε0.le) hR
      (by positivity) (fun x _ => hw x) hsum).2
    refine h6.trans (mul_le_mul_of_nonneg_right (le_of_eq ?_) (by positivity))
    have h7 : C / ε * (12 * max C₁ 0 * ε * (r ^ (-δ) * q)) = B * r ^ (-δ) := by
      simp only [B]
      field_simp
    have h8 : r ^ (-δ) = (r ^ (-(δ / 2))) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
      congr 1
      push_cast
      ring
    rw [h7, h8, Real.sqrt_mul hB, Real.sqrt_sq (by positivity)]
  · have h6 := (h5.pair_le (Z := Z.filter fun x => ¬p x) (u := u) (m := m) (Real.sqrt_nonneg _)
      (fun x hx => (Finset.mem_filter.mp hx).2)
      (fun x _ => MemLp.of_bound (hum x).aestronglyMeasurable b (ae_of_all _ (hub x))) fun x _ => by
        obtain ⟨i1, h7⟩ := hm₂ R hR (sample R g) hg' x
        rw [Real.sq_sqrt (le_max_right _ _)]
        refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun η => sq_nonneg _) i1
          (ae_of_all _ fun η => ?_)) (h7.trans (le_max_left _ _))
        simp only
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_stream_le hβ R x η) 2).2
    refine h6.trans (le_trans ?_ h3)
    refine mul_le_of_le_one_right (Real.sqrt_nonneg _) ?_
    rw [Nat.cast_one, Real.rpow_neg_one]
    exact inv_le_one_of_one_le₀ hR1

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair
end
