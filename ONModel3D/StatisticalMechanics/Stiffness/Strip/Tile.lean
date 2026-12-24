module

public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Gap
public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Annulus
public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Translate
public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Weight
public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Outside
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The mean square of the weighted average of the balanced potential over a tile is at
most the energy of the potential of this tile near the source divided by the scale.
The energy moves with the tile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip

open Filter MeasureTheory
open Color
open Mark (Axes)
open Stiffness.Compact (bulk sample Within Source)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Topology
open Retain (stretch stretch_pos)
open Stiffness.Geometry (bondsIn mem_bondsIn)

variable {N : ℕ+} {β c d₀ : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)} {n L : ℕ}

/-- The bonds near the source. -/
def base (n L R : ℕ) : Finset LatticeBond := bondsIn (box (L * R + Span.reach n))

theorem energy_rows (hβ : 0 ≤ β) (E : Axes N) (n L R : ℕ) (u : Site → SpinConfiguration N → ℝ)
    (η : SpinConfiguration N) : ∑ i ∈ box (L * R), Span.energyAt β E n i (fun y => u y η) η ≤
      (box (Span.reach n)).card * ∑ e ∈ base n L R, rise β E u e η := by
  have h0 (e) := rise_nonneg (E := E) hβ u e η
  have h1 (i : Site) (hi : i ∈ box (L * R)) : Span.energyAt β E n i (fun y => u y η) η =
      ∑ e ∈ base n L R, if e ∈ bondsIn (move i (box (Span.reach n))) then rise β E u e η else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun e _ => rfl
    ext e
    rw [Finset.mem_filter, base, mem_bondsIn, mem_bondsIn]
    refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
    have h2 {y : Site} (hy : y ∈ move i (box (Span.reach n))) : y ∈ box (L * R + Span.reach n) := by
      rw [Geometry.mem_move_box] at hy
      rw [Pressure.box_mem_iff] at hi ⊢
      intro j
      have h4 := abs_le.mp (hy j)
      have h5 := hi j
      push_cast at h4 h5 ⊢
      constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]
    exact ⟨h2 h.1, h2 h.2⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (h0 e)
  have h3 : (box (L * R)).filter (fun i => e ∈ bondsIn (move i (box (Span.reach n)))) ⊆
      move e.1 (box (Span.reach n)) := fun i hi => by
    have h4 := (mem_bondsIn.mp (Finset.mem_filter.mp hi).2).1
    rw [Geometry.mem_move_box] at h4 ⊢
    intro j
    rw [abs_sub_comm]
    exact h4 j
  have h4 := Finset.card_le_card h3
  rw [show (move e.1 (box (Span.reach n))).card = (box (Span.reach n)).card from Finset.card_map _] at h4
  exact_mod_cast h4

theorem card_base_le (n L : ℕ) {R : ℕ} (hR : max 1 (Span.reach n) ≤ R) :
    ((base n L R).card : ℝ) ≤ 3 * (2 * L + 3) ^ 3 * (R:ℝ) ^ 3 := by
  have h1 : (1:ℝ) ≤ R := by exact_mod_cast (le_max_left _ _).trans hR
  have h2 : (Span.reach n : ℝ) ≤ R := by exact_mod_cast (le_max_right _ _).trans hR
  have h3 : (base n L R).card ≤ (box (L * R + Span.reach n)).card * 3 := by
    refine (Finset.card_filter_le _ _).trans_eq ?_
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  have h4 : ((base n L R).card : ℝ) ≤ (box (L * R + Span.reach n)).card * 3 := by exact_mod_cast h3
  refine h4.trans ?_
  have h5 : ((box (L * R + Span.reach n)).card : ℝ) ≤ ((2 * L + 3) * R) ^ 3 := by
    rw [Pressure.box_card]
    push_cast
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    linarith
  rw [mul_pow] at h5
  linarith

/-- The energy near the source of the potential of a region, and the error. -/
theorem exists_tile_bound (hβ : 0 ≤ β) (hL : 1 ≤ L) (hc : 0 < c) (hd : 0 < d₀)
    (hs : Span.HasSpan β E ν n) (hdec : Span.HasDecay β E ν E.p) :
    ∃ A b : ℝ, 0 ≤ A ∧ 0 < b ∧ ∀ R : ℕ, max 1 (Span.reach n) ≤ R → ∀ g : Site → ℝ, (∀ x, |g x| ≤ 1) →
      ∀ P : Finset Site, (P.card : ℝ) ≤ (R:ℝ) ^ 3 →
        ∫ η, ((∑ x ∈ P, height β 0 (amplitude E.p η) x * balanced β E n c d₀ L R g x η) /
          (R:ℝ) ^ 3) ^ 2 ∂(shade E ν).toMeasure ≤
            A * ((∑ e ∈ base n L R, ∫ η, rise β E (bulk β E R P 1) e η ∂(shade E ν).toMeasure) / R +
              (R:ℝ) ^ 4 * stretch b R) := by
  obtain ⟨C₁, h1⟩ := hs.site
  obtain ⟨C₂, h2⟩ := hs.bond
  obtain ⟨C₃, b, hC₃, hb, h3⟩ := exists_gap hβ hL hdec hs.pinning
  let C := max (max C₁ C₂) 0
  have hC : 0 ≤ C := le_max_right _ _
  let K : ℝ := (box (Span.reach n)).card
  have hK : 0 ≤ K := Nat.cast_nonneg _
  let M : ℝ := 800 * C * (2 * L + 1) ^ 2 * K
  have hM : 0 ≤ M := by positivity
  let A₁ : ℝ := M * (2 * d₀)
  let A₂ : ℝ := M * (3 * (2 * L + 3) ^ 3 * (8 * β)) * C₃
  let A₃ : ℝ := 8 * (2 * L + 1) ^ 3 * C₃
  have hA₁ : 0 ≤ A₁ := by positivity
  have hA₂ : 0 ≤ A₂ := by positivity
  have hA₃ : 0 ≤ A₃ := by positivity
  refine ⟨A₁ + A₂ + A₃, b, by positivity, hb, fun R hR g hg P hP => ?_⟩
  obtain ⟨k1, k2, k3, k4⟩ := h3 R hR
  have hR1 : (1:ℝ) ≤ R := by exact_mod_cast (le_max_left _ _).trans hR
  have hR0 : (0:ℝ) < R := by linarith
  let μ := (shade E ν).toMeasure
  let u := bulk β E R P 1
  have hu (y) (η) : |u y η| ≤ R := by
    refine (abs_bulk_le hβ E R P 1 y η).trans ?_
    simp only [Pi.one_apply, abs_one, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [div_le_iff₀ (by positivity)]
    exact hP.trans_eq (by ring)
  have hri (e) : Integrable (rise β E u e) μ :=
    integrable_rise hβ (fun x => measurable_bulk hβ E R P 1 x) hu e
  let W (η : SpinConfiguration N) : ℝ := ∑ e ∈ base n L R, rise β E u e η
  have hW0 (η) : 0 ≤ W η := Finset.sum_nonneg fun e _ => rise_nonneg hβ u e η
  have hWi : Integrable W μ := integrable_finsetSum _ fun e _ => hri e
  have hW1 (η) : W η ≤ 3 * (2 * L + 3) ^ 3 * (8 * β) * (R:ℝ) ^ 5 := by
    refine (Finset.sum_le_card_nsmul _ _ (2 * β * (2 * R) ^ 2) fun e _ => ?_).trans ?_
    · have h4 := conductance_mem hβ E e η
      refine mul_le_mul h4.2 ?_ (sq_nonneg _) (h4.1.trans h4.2)
      rw [← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 2
      linarith [hu (target e) η, hu e.1 η]
    · rw [nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (card_base_le n L hR) (by positivity)).trans_eq ?_
      ring
  let X := costGap β E n L R
  let Y := heightGap β E L R
  have hY0 (η) : 0 ≤ Y η := heightGap_nonneg hβ E L R η
  have hYi : Integrable Y μ := Integrable.of_bound (measurable_heightGap hβ E L R).aestronglyMeasurable
    (box (L * R)).card (.of_forall fun η => by
      rw [Real.norm_of_nonneg (hY0 η)]
      exact heightGap_le hβ E L R η)
  have hm2 : (2 * ((L:ℝ) * R) + 1) ^ 2 ≤ (2 * L + 1) ^ 2 * (R:ℝ) ^ 2 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    linarith
  have hpt : ∀ᵐ η ∂μ, ((∑ x ∈ P, height β 0 (amplitude E.p η) x * balanced β E n c d₀ L R g x η) /
      (R:ℝ) ^ 3) ^ 2 ≤ A₁ / R * W η + (M * (3 * (2 * L + 3) ^ 3 * (8 * β)) * R) * X η +
        (8 * (2 * L + 1) ^ 3 / R) * Y η := by
    filter_upwards [h1, h2, k2] with η e1 e2 hX
    have hen (v : Site → ℝ) (i : Site) : 0 ≤ Span.energyAt β E n i v η :=
      Finset.sum_nonneg fun e _ => mul_nonneg (conductance_mem hβ E e η).1 (sq_nonneg _)
    have hD (i) : 0 ≤ Span.cost β E n i η := zero_le_one.trans (Span.one_le_cost hβ E n i η)
    have h4 := region_sq_le (g := g) (P := P) hβ hC hc hd ((le_max_left _ _).trans hR) hg
      (fun v i k => (e1 v i k).trans (by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
          (mul_nonneg (hD i) (hen v i))))
      (fun v i e he f hf => (e2 v i e he f hf).trans (by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
          (mul_nonneg (hD i) (hen v i)))) hen hX hP
    have h5 : ∑ i ∈ box (L * R), Span.energyAt β E n i (fun y => u y η) η ≤ K * W η :=
      energy_rows hβ E n L R u η
    have h6 : (Y η) ^ 2 ≤ (2 * L + 1) ^ 3 * (R:ℝ) ^ 3 * Y η := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right ((heightGap_le hβ E L R η).trans
        (card_source_le L ((le_max_left _ _).trans hR))) (hY0 η)
    have h7 : X η * W η ≤ X η * (3 * (2 * L + 3) ^ 3 * (8 * β) * (R:ℝ) ^ 5) :=
      mul_le_mul_of_nonneg_left (hW1 η) hX
    rw [div_pow, div_le_iff₀ (by positivity)]
    refine h4.trans ?_
    have h8 : 0 ≤ 2 * d₀ * (R:ℝ) ^ 3 + X η := by positivity
    have h9 : 800 * C * (2 * (L * R) + 1) ^ 2 * ((2 * d₀ * (R:ℝ) ^ 3 + X η) *
        ∑ i ∈ box (L * R), Span.energyAt β E n i (fun y => u y η) η) ≤
          800 * C * ((2 * L + 1) ^ 2 * (R:ℝ) ^ 2) * ((2 * d₀ * (R:ℝ) ^ 3 + X η) * (K * W η)) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hm2 (by positivity))
        (mul_le_mul_of_nonneg_left h5 h8) (mul_nonneg h8 (Finset.sum_nonneg fun i _ => hen _ i))
          (by positivity)
    refine (add_le_add h9 le_rfl).trans ?_
    have h10 : 800 * C * ((2 * L + 1) ^ 2 * (R:ℝ) ^ 2) * ((2 * d₀ * (R:ℝ) ^ 3 + X η) * (K * W η)) =
        A₁ * (R:ℝ) ^ 5 * W η + M * (R:ℝ) ^ 2 * (X η * W η) := by
      simp only [A₁, M]
      ring
    have h11 : (A₁ / R * W η + (M * (3 * (2 * L + 3) ^ 3 * (8 * β)) * R) * X η +
        (8 * (2 * L + 1) ^ 3 / R) * Y η) * ((R:ℝ) ^ 3) ^ 2 = A₁ * (R:ℝ) ^ 5 * W η +
          M * (R:ℝ) ^ 2 * (X η * (3 * (2 * L + 3) ^ 3 * (8 * β) * (R:ℝ) ^ 5)) +
            8 * (R:ℝ) ^ 2 * ((2 * L + 1) ^ 3 * (R:ℝ) ^ 3 * Y η) := by
      field_simp
    rw [h10, h11]
    have h12 := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ M * (R:ℝ) ^ 2)
    have h13 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 8 * (R:ℝ) ^ 2)
    change _ + 8 * ((R:ℝ) * Y η) ^ 2 ≤ _
    rw [mul_pow]
    linarith
  have hbig : Integrable (fun η => A₁ / R * W η + (M * (3 * (2 * L + 3) ^ 3 * (8 * β)) * R) * X η +
      (8 * (2 * L + 1) ^ 3 / R) * Y η) μ :=
    ((hWi.const_mul _).add (k3.const_mul _)).add (hYi.const_mul _)
  refine (integral_mono_of_nonneg (.of_forall fun η => sq_nonneg _) hbig hpt).trans ?_
  rw [integral_add (by exact (hWi.const_mul _).add (k3.const_mul _)) (hYi.const_mul _),
    integral_add (hWi.const_mul _) (k3.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_finsetSum _ fun e _ => hri e]
  let S₀ := ∑ e ∈ base n L R, ∫ η, rise β E u e η ∂μ
  have hS₀ : 0 ≤ S₀ := Finset.sum_nonneg fun e _ => integral_nonneg fun η => rise_nonneg hβ u e η
  let s := stretch b R
  have hs0 : 0 ≤ s := (stretch_pos _ _).le
  have j1 : (M * (3 * (2 * L + 3) ^ 3 * (8 * β)) * R) * ∫ η, X η ∂μ ≤ A₂ * ((R:ℝ) ^ 4 * s) := by
    refine (mul_le_mul_of_nonneg_left k4 (by positivity)).trans_eq ?_
    simp only [A₂, s]
    ring
  have j2 : (8 * (2 * L + 1) ^ 3 / R) * ∫ η, Y η ∂μ ≤ A₃ * ((R:ℝ) ^ 4 * s) := by
    refine (mul_le_mul_of_nonneg_left k1 (by positivity)).trans ?_
    have e : 8 * (2 * L + 1) ^ 3 / R * (C₃ * (R:ℝ) ^ 3 * stretch b R) = A₃ * ((R:ℝ) ^ 2 * s) := by
      simp only [A₃, s]
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hs0) hA₃
    exact pow_le_pow_right₀ hR1 (by norm_num)
  have j3 : A₁ / R * S₀ = A₁ * (S₀ / R) := by ring
  have j4 : 0 ≤ S₀ / R := by positivity
  have j5 : 0 ≤ (R:ℝ) ^ 4 * s := by positivity
  change A₁ / R * S₀ + _ + _ ≤ (A₁ + A₂ + A₃) * (S₀ / R + (R:ℝ) ^ 4 * s)
  rw [j3]
  have j6 := mul_nonneg (add_nonneg hA₂ hA₃) j4
  have j7 := mul_nonneg hA₁ j5
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip
end
