module

public import ONModel3D.StatisticalMechanics.Stiffness.Retain.Moment
public import ONModel3D.StatisticalMechanics.Stiffness.Retain.Price
import ONModel3D.StatisticalMechanics.Stiffness.Retain.Detour
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The average weight over a box and the price of the weights have all moments,
uniformly in the scale and in the centre of the box, road.md section 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Retain

open Filter MeasureTheory
open QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Classical ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {D : Ω → Set Site}
  {C c : ℝ} {p : ℝ≥0∞}

/-- The weights seen from the site z. -/
def shifted (D : Set Site) (z : Site) (e : LatticeBond) : ℝ := weight D (z + e.1, e.2)

theorem one_le_shifted (D : Set Site) (z : Site) (e : LatticeBond) : 1 ≤ shifted D z e :=
  one_le_weight _ _

theorem IsRandom.load (h : IsRandom D) (z : Site) (s : ℕ) :
    Measurable fun ω => load (shifted (D ω) z) s :=
  (Finset.measurable_sum _ fun e _ => (h.weight (z + e.1, e.2)).pow_const _).div_const _

theorem IsRandom.price (h : IsRandom D) (z : Site) (R : ℕ) :
    Measurable fun ω => price (shifted (D ω) z) R :=
  Measurable.tsum fun _ =>
    ((h.load z _).const_add 1).ennreal_ofReal.const_mul _

private theorem bonds_card {s : ℕ} (hs : 0 < s) : ((bondsIn (box s)).card : ℝ) ≤ 81 * (s:ℝ) ^ 3 := by
  have h1 : (bondsIn (box s)).card ≤ (2*s+1) ^ 3 * 3 := by
    refine (Finset.card_filter_le _ _).trans_eq ?_
    rw [Finset.card_product, Pressure.box_card, Finset.card_univ, Fintype.card_fin]
  have h2 : ((bondsIn (box s)).card : ℝ) ≤ (2*(s:ℝ)+1) ^ 3 * 3 := by exact_mod_cast h1
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have h3 : (2*(s:ℝ)+1) ^ 3 ≤ (3 * s) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hs']) 3
  linarith only [h2, h3]

/-- A power of the average weight is an average of powers, up to a constant. -/
theorem load_pow_le {W : LatticeBond → ℝ} (hW : ∀ e, 1 ≤ W e) {s : ℕ} (hs : 0 < s) (n : ℕ) :
    load W s ^ (n+1) ≤ 81 ^ n / (s:ℝ) ^ 3 * ∑ e ∈ bondsIn (box s), W e ^ (2*(n+1)) := by
  have hs0 : (0:ℝ) < s := by exact_mod_cast hs
  have h1 : load W s ≤ (∑ e ∈ bondsIn (box s), W e ^ 2) / (s:ℝ) ^ 3 := by
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun e _ => ?_) (by positivity)
    exact_mod_cast Real.rpow_le_rpow_of_exponent_le (hW e) (by norm_num : (3/2:ℝ) ≤ (2:ℕ))
  have hS : 0 ≤ ∑ e ∈ bondsIn (box s), W e ^ (2*(n+1)) :=
    Finset.sum_nonneg fun e _ => pow_nonneg (zero_le_one.trans (hW e)) _
  have h2 : (∑ e ∈ bondsIn (box s), W e ^ 2) ^ (n+1) ≤
      (81 * (s:ℝ) ^ 3) ^ n * ∑ e ∈ bondsIn (box s), W e ^ (2*(n+1)) := by
    have hne : (0:ℝ) < (bondsIn (box s)).card := by
      refine Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨(0,0), mem_bondsIn.mpr ⟨?_, ?_⟩⟩)
      · exact (Pressure.box_mem_iff _ _).mpr fun i => by simp
      · refine (Pressure.box_mem_iff _ _).mpr fun i => ?_
        simp only [target, zero_add]
        by_cases hi : i = 0
        · subst hi
          simp only [Pi.single_eq_same]
          omega
        · simp only [Pi.single_eq_of_ne hi]
          omega
    have h := pow_sum_div_card_le_sum_pow (s := bondsIn (box s)) (f := fun e => W e ^ 2)
      (fun e _ => sq_nonneg _) n
    simp only [← pow_mul] at h
    rw [div_le_iff₀ (by positivity), mul_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hne.le (bonds_card hs) n) hS)
  refine (pow_le_pow_left₀ (load_nonneg (fun e => one_pos.trans_le (hW e)) s) h1 _).trans ?_
  rw [div_pow, div_le_iff₀ (by positivity)]
  refine h2.trans_eq ?_
  field_simp
  ring

/-- The moments of the average weights. -/
theorem exists_load_moment (hC : 0 ≤ C) (hc : 0 < c) (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {D : Ω → Set Site} {p : ℝ≥0∞},
      IsRandom D → IsSparse Q D p C c → ∀ (z : Site) (s : ℕ), 0 < s →
        ∫⁻ ω, ENNReal.ofReal (load (shifted (D ω) z) s ^ (n+1)) ∂Q ≤ p * ENNReal.ofReal K := by
  obtain ⟨K, hK, h⟩ := exists_weight_moment hC hc (2*(n+1))
  refine ⟨81 ^ (n+1) * K, by positivity, fun {Ω _ Q D p} hD hs z s hs0 => ?_⟩
  have hs0' : (0:ℝ) < s := by exact_mod_cast hs0
  have hle (ω : Ω) : ENNReal.ofReal (load (shifted (D ω) z) s ^ (n+1)) ≤
      ENNReal.ofReal (81 ^ n / (s:ℝ) ^ 3) * ∑ e ∈ bondsIn (box s),
        ENNReal.ofReal (weight (D ω) (z + e.1, e.2) ^ (2*(n+1))) := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun e _ => pow_nonneg (zero_le_one.trans (one_le_weight _ _)) _,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (load_pow_le (one_le_shifted (D ω) z) hs0 n)
  refine (lintegral_mono hle).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ fun e _ =>
    ((hD.weight _).pow_const _).ennreal_ofReal]
  refine (mul_le_mul_right (Finset.sum_le_card_nsmul _ _ _ fun e _ => h hD hs (z + e.1, e.2)) _).trans ?_
  rw [nsmul_eq_mul, mul_left_comm _ p, mul_left_comm _ p, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
  calc
    _ ≤ 81 ^ n / (s:ℝ) ^ 3 * (81 * (s:ℝ) ^ 3 * K) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (bonds_card hs0) hK) (by positivity)
    _ = _ := by field_simp; ring

/-- The moments of the price. -/
theorem exists_price_moment (hC : 0 ≤ C) (hc : 0 < c) (k : ℕ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {D : Ω → Set Site} {p : ℝ≥0∞},
      IsRandom D → IsSparse Q D p C c → ∀ (z : Site) (R : ℕ), 0 < R →
        ∫⁻ ω, price (shifted (D ω) z) R ^ k ∂Q ≤ p * ENNReal.ofReal K := by
  rcases k with _ | n
  · refine ⟨1, zero_le_one, fun {Ω _ Q D p} hD hs z R hR => ?_⟩
    simpa using hs.univ_le
  obtain ⟨K, hK, h⟩ := exists_load_moment hC hc n
  let S := ∑' j, scaleRate j
  have hS : 0 ≤ S := tsum_nonneg fun j => (scaleRate_pos j).le
  refine ⟨S ^ (n+1) * (2 ^ n * (1 + K)), by positivity, fun {Ω _ Q D p} hD hs z R hR => ?_⟩
  have hw : ∑' j, ENNReal.ofReal (scaleRate j) = ENNReal.ofReal S :=
    (ENNReal.ofReal_tsum_of_nonneg (fun j => (scaleRate_pos j).le) summable_scaleRate).symm
  let L (j : ℕ) (ω : Ω) := load (shifted (D ω) z) (2 ^ j * R)
  have hL (j : ℕ) (ω : Ω) : 0 ≤ L j ω :=
    load_nonneg (fun e => one_pos.trans_le (one_le_shifted _ _ e)) _
  have hone (j : ℕ) : ∫⁻ ω, ENNReal.ofReal (1 + L j ω) ^ (n+1) ∂Q ≤
      p * ENNReal.ofReal (2 ^ n * (1 + K)) := by
    have hle (ω : Ω) : ENNReal.ofReal (1 + L j ω) ^ (n+1) ≤ ENNReal.ofReal (2 ^ n) *
        (1 + ENNReal.ofReal (L j ω ^ (n+1))) := by
      have hh := hL j ω
      rw [← ENNReal.ofReal_pow (by linarith only [hh]), ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add zero_le_one (pow_nonneg hh _), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      simpa using add_pow_le zero_le_one hh (n+1)
    refine (lintegral_mono hle).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
      lintegral_const, one_mul, ENNReal.ofReal_mul (by positivity), mul_left_comm]
    refine mul_le_mul_right ?_ _
    rw [ENNReal.ofReal_add zero_le_one hK, ENNReal.ofReal_one, mul_add, mul_one]
    exact add_le_add hs.univ_le (h hD hs z _ (by positivity))
  refine (lintegral_mono fun ω => weighted_pow (fun j => ENNReal.ofReal (scaleRate j))
    (fun j => ENNReal.ofReal (1 + L j ω)) n).trans ?_
  have hm (j : ℕ) : Measurable fun ω => ENNReal.ofReal (1 + L j ω) ^ (n+1) :=
    (((hD.load z _).const_add 1).ennreal_ofReal).pow_const _
  rw [hw, lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
    lintegral_tsum fun j => ((hm j).const_mul _).aemeasurable]
  simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (tsum_le_tsum fun j => mul_le_mul_right (hone j) _) _).trans_eq ?_
  rw [ENNReal.tsum_mul_right, hw, ENNReal.ofReal_mul (by positivity : 0 ≤ S ^ (n+1)),
    ENNReal.ofReal_pow hS]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Retain
end
