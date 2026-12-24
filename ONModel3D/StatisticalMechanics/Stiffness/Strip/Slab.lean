module

public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Arrive
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The mean square of the balanced potential in a slab with random weights,
continuity/variable.md (7). A weight is either small compared with a power of the
distance, or it is paid by its moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip

open Filter MeasureTheory
open Color
open Mark (Axes)
open Stiffness.Compact (bulk sample)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Topology
open Stiffness.Compact (Moderate)

variable {N : ℕ+} {β c d₀ : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)} {n L : ℕ}

/-- A weight is at most λ or it is paid by its powers. -/
theorem weight_split {k v s Λ : ℝ} (hv : 0 ≤ v) (hs : s ∈ Set.Icc (0:ℝ) 1) (hΛ : 0 < Λ) (q : ℕ) :
    k ^ 2 * s ^ 2 * v ≤ Λ * (s * v) + (Λ ^ q)⁻¹ * (|k| ^ (2 * q + 2) * v) := by
  have hs2 : s ^ 2 ≤ s := (sq s).trans_le (mul_le_of_le_one_left hs.1 hs.2)
  have hk : 0 ≤ k ^ 2 := sq_nonneg k
  have hsv : 0 ≤ s * v := mul_nonneg hs.1 hv
  by_cases h : k ^ 2 ≤ Λ
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    calc k ^ 2 * s ^ 2 * v ≤ k ^ 2 * s * v := by gcongr
      _ = k ^ 2 * (s * v) := by ring
      _ ≤ Λ * (s * v) := mul_le_mul_of_nonneg_right h hsv
  · refine le_add_of_nonneg_of_le (mul_nonneg hΛ.le hsv) ?_
    have h1 : 1 ≤ (Λ ^ q)⁻¹ * (k ^ 2) ^ q := by
      rw [← div_eq_inv_mul, one_le_div (by positivity)]
      exact pow_le_pow_left₀ hΛ.le (not_le.mp h).le q
    have h2 : |k| ^ (2 * q + 2) = (k ^ 2) ^ q * k ^ 2 := by
      rw [pow_add, pow_mul, sq_abs]
    rw [h2]
    calc k ^ 2 * s ^ 2 * v ≤ k ^ 2 * 1 * v := by
          have : s ^ 2 ≤ 1 := pow_le_one₀ hs.1 hs.2
          gcongr
      _ = 1 * (k ^ 2 * v) := by ring
      _ ≤ (Λ ^ q)⁻¹ * (k ^ 2) ^ q * (k ^ 2 * v) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring

theorem smallSlabs (hβ : 0 ≤ β) (hn : 1 ≤ n) (hmom : HasMoments β E ν n c d₀ L)
    (h : ∃ δ C l₀ : ℝ, 0 < δ ∧ 0 ≤ C ∧ 1 ≤ l₀ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop,
      ∀ g : Site → ℝ, (∀ x, |g x| ≤ 1) → ∀ l : ℝ, l₀ ≤ l → l ≤ (R:ℝ) ^ (201/100 : ℝ) →
        ∀ (i : Fin 3) (s : ℝ), (∑ x ∈ ring l ε R i s, ∫ η, Walk.speed β E x η *
          balanced β E n c d₀ L R g x η ^ 2 ∂(shade E ν).toMeasure) / (R:ℝ) ^ 3 ≤ C * ε * l ^ (-δ)) :
    SmallSlabs β E ν n c d₀ L := by
  obtain ⟨δ₀, C, l₀, hδ₀, hC, hl₀, h1⟩ := h
  let μ := (shade E ν).toMeasure
  let δ := min δ₀ 1
  have hδ : 0 < δ := lt_min hδ₀ one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  obtain ⟨q, hq⟩ : ∃ q : ℕ, 3 ≤ δ / 2 * q := by
    obtain ⟨q, hq⟩ := exists_nat_ge (6 / δ)
    refine ⟨q, ?_⟩
    rw [div_le_iff₀ hδ] at hq
    linarith
  obtain ⟨m₄, hm₄⟩ := hmom 4
  refine ⟨δ / 2, l₀, half_pos hδ, hl₀, fun κ => ?_⟩
  let P : ℝ := √(max (κ (2 * (2 * q + 2))) 0) * √(max m₄ 0)
  refine ⟨C + 75 * P, fun ε hε _ => ?_⟩
  have hεR : ∀ᶠ R : ℕ in atTop, 1 ≤ ε * R :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hε).eventually_ge_atTop 1
  filter_upwards [h1 ε hε, hεR, eventually_ge_atTop 1] with R g1 hεR hR1 g hg l hl hl' i s K hK
  have hl1 : 1 ≤ l := hl₀.trans hl
  have hl0 : 0 < l := by linarith
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR1
  have hR3 : (0:ℝ) < (R:ℝ) ^ 3 := by positivity
  let V := balanced β E n c d₀ L R g
  have hVm (x) : Measurable (V x) := measurable_balanced hβ E hn c d₀ L R g x
  let Λ : ℝ := l ^ (δ / 2)
  have hΛ : 0 < Λ := Real.rpow_pos_of_pos hl0 _
  have hs (x) (η : SpinConfiguration N) : Walk.speed β E x η ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (magnet_nonneg hβ le_rfl (amplitude_nonneg' _ _) x)
      (magnet_nonneg hβ le_rfl (amplitude_nonneg' _ _) x), Walk.speed_le_one β E x η hβ⟩
  have hV2 (x) : MemLp (fun η => V x η ^ 2) 2 μ := by
    refine (memLp_two_iff_integrable_sq ((hVm x).pow_const 2).aestronglyMeasurable).mpr
      ((hm₄ R hR1 g hg x).1.congr (.of_forall fun η => ?_))
    change |V x η| ^ 4 = (V x η ^ 2) ^ 2
    rw [← pow_mul, Even.pow_abs (by decide)]
  have hKm (x) : AEStronglyMeasurable (fun η => |K x η| ^ (2 * q + 2)) μ := (hK x (2 * q + 2)).1.1
  have hK2 (x) : MemLp (fun η => |K x η| ^ (2 * q + 2)) 2 μ := by
    refine (memLp_two_iff_integrable_sq (hKm x)).mpr ((hK x (2 * (2 * q + 2))).1.congr
      (.of_forall fun η => ?_))
    change |K x η| ^ (2 * (2 * q + 2)) = (|K x η| ^ (2 * q + 2)) ^ 2
    rw [← pow_mul, mul_comm]
  have i1 (x) : Integrable (fun η => Walk.speed β E x η * V x η ^ 2) μ := by
    refine ((hV2 x).integrable one_le_two).bdd_mul (Walk.measurable_speed hβ E x).aestronglyMeasurable
      (c := 1) (.of_forall fun η => ?_)
    rw [Real.norm_of_nonneg (hs x η).1]
    exact (hs x η).2
  have i2 (x) : Integrable (fun η => |K x η| ^ (2 * q + 2) * V x η ^ 2) μ := (hK2 x).integrable_mul (hV2 x)
  have b2 (x) : ∫ η, |K x η| ^ (2 * q + 2) * V x η ^ 2 ∂μ ≤ P := by
    have e := Compact.integral_mul_le (hK2 x) (hV2 x)
    have e1 : (fun η => |(|K x η| ^ (2 * q + 2) * V x η ^ 2)|) = fun η => |K x η| ^ (2 * q + 2) * V x η ^ 2 := by
      funext η
      exact abs_of_nonneg (by positivity)
    rw [e1] at e
    refine e.trans (mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _))
    · refine le_trans (le_of_eq (integral_congr_ae (.of_forall fun η => ?_)))
        ((hK x (2 * (2 * q + 2))).2.trans (le_max_left _ _))
      change (|K x η| ^ (2 * q + 2)) ^ 2 = |K x η| ^ (2 * (2 * q + 2))
      rw [← pow_mul, mul_comm]
    · refine le_trans (le_of_eq (integral_congr_ae (.of_forall fun η => ?_)))
        ((hm₄ R hR1 g hg x).2.trans (le_max_left _ _))
      change (V x η ^ 2) ^ 2 = |V x η| ^ 4
      rw [← pow_mul, Even.pow_abs (by decide)]
  have hsite (x) : ∫ η, K x η ^ 2 * Walk.speed β E x η ^ 2 * V x η ^ 2 ∂μ ≤
      Λ * ∫ η, Walk.speed β E x η * V x η ^ 2 ∂μ + (Λ ^ q)⁻¹ * P := by
    have e := integral_mono_of_nonneg (μ := μ)
      (f := fun η => K x η ^ 2 * Walk.speed β E x η ^ 2 * V x η ^ 2)
      (g := fun η => Λ * (Walk.speed β E x η * V x η ^ 2) +
        (Λ ^ q)⁻¹ * (|K x η| ^ (2 * q + 2) * V x η ^ 2))
      (.of_forall fun η => by positivity) (((i1 x).const_mul Λ).add ((i2 x).const_mul _))
      (.of_forall fun η => weight_split (sq_nonneg _) (hs x η) hΛ q)
    refine e.trans ?_
    rw [integral_add ((i1 x).const_mul Λ) ((i2 x).const_mul _), integral_const_mul, integral_const_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (b2 x) (by positivity))
  have hP : 0 ≤ P := by positivity
  have hsum := g1 g hg l hl hl' i s
  have hcard : ((ring l ε R i s).card : ℝ) / (R:ℝ) ^ 3 ≤ 75 * ε * l ^ 2 := by
    rw [div_le_iff₀ hR3]
    exact card_ring_le hR1 hl1 hεR i s
  have hΛq : (Λ ^ q)⁻¹ * l ^ 2 ≤ l ^ (-(δ / 2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hl0.le, ← Real.rpow_neg hl0.le, ← Real.rpow_natCast l 2,
      ← Real.rpow_add hl0]
    refine Real.rpow_le_rpow_of_exponent_le hl1 ?_
    push_cast
    linarith
  have hΛ1 : Λ * l ^ (-δ₀) ≤ l ^ (-(δ / 2)) := by
    rw [← Real.rpow_add hl0]
    refine Real.rpow_le_rpow_of_exponent_le hl1 ?_
    have : δ ≤ δ₀ := min_le_left _ _
    linarith
  calc (∑ x ∈ ring l ε R i s, ∫ η, K x η ^ 2 * Walk.speed β E x η ^ 2 * V x η ^ 2 ∂μ) / (R:ℝ) ^ 3
      ≤ (∑ x ∈ ring l ε R i s, (Λ * ∫ η, Walk.speed β E x η * V x η ^ 2 ∂μ + (Λ ^ q)⁻¹ * P)) / (R:ℝ) ^ 3 :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => hsite x) hR3.le
    _ = Λ * ((∑ x ∈ ring l ε R i s, ∫ η, Walk.speed β E x η * V x η ^ 2 ∂μ) / (R:ℝ) ^ 3) +
          ((ring l ε R i s).card : ℝ) / (R:ℝ) ^ 3 * ((Λ ^ q)⁻¹ * P) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ Λ * (C * ε * l ^ (-δ₀)) + 75 * ε * l ^ 2 * ((Λ ^ q)⁻¹ * P) := by gcongr
    _ = C * ε * (Λ * l ^ (-δ₀)) + 75 * P * ε * ((Λ ^ q)⁻¹ * l ^ 2) := by ring
    _ ≤ C * ε * l ^ (-(δ / 2)) + 75 * P * ε * l ^ (-(δ / 2)) := by gcongr
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip
end
