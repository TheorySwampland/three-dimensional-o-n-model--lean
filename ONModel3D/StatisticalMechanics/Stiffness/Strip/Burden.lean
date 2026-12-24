module

public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Fair
public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Family
public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Gap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Tiles with large weights contribute little to the square sum over a slab, because the
averages of the powers of the weights over a tile have all moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip

open Filter MeasureTheory
open Color
open Mark (Axes)
open Stiffness.Compact (bulk sample)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Topology
open Stiffness.Compact (Moderate Nearby)
open Retain (HasRetainedSet obstacle agent)
open Stiffness.Geometry (bondsIn slab)

variable {N : ℕ+} {β t : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem card_tile_bonds (R : ℕ) (z : Site) : ((bondsIn (tile R z)).card : ℝ) ≤ 3 * (R:ℝ) ^ 3 := by
  have h : (bondsIn (tile R z)).card ≤ (tile R z).card * 3 := by
    refine (Finset.card_filter_le _ _).trans_eq ?_
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  rw [tile, card_cube] at h
  have h1 : ((bondsIn (tile R z)).card : ℝ) ≤ (R:ℝ) ^ 3 * 3 := by exact_mod_cast h
  linarith

theorem burden_nonneg (β : ℝ) (E : Axes N) (t : ℝ) (R : ℕ) (z : Site) (η : SpinConfiguration N) :
    0 ≤ burden β E t R z η :=
  div_nonneg (Finset.sum_nonneg fun e _ => by positivity) (by positivity)

theorem measurable_burden (h : HasRetainedSet β E ν t) (R : ℕ) (z : Site) :
    Measurable (burden β E t R z) :=
  (Finset.measurable_fun_sum _ fun e _ =>
    ((h.stationary.measurable_weight e).pow_const 2).pow_const 3).div_const _

/-- The average third power of the squared weights has all moments. -/
theorem exists_burden_moderate (h : HasRetainedSet β E ν t) : ∃ m : ℕ → ℝ, ∀ R : ℕ, 1 ≤ R → ∀ z,
    Moderate (shade E ν).toMeasure m (burden β E t R z) := by
  obtain ⟨mW, hW⟩ := exists_weight_moderate h
  have h0 (q) : 0 ≤ mW q := (hW (0, 0)).nonneg q
  refine ⟨fun q => 3 ^ q * mW (6 * q) + 1, fun R hR z => ?_⟩
  have hR3 : (0:ℝ) < (R:ℝ) ^ 3 := by positivity
  let B := bondsIn (tile R z)
  let W (e : LatticeBond) (η : SpinConfiguration N) := Retain.weight (obstacle β E t η η) e
  have hW1 (e) (η) : 0 ≤ W e η := zero_le_one.trans (Retain.one_le_weight _ e)
  have hWi (k : ℕ) (e) : Integrable (fun η => W e η ^ k) (shade E ν).toMeasure ∧
      ∫ η, W e η ^ k ∂(shade E ν).toMeasure ≤ mW k := by
    have h1 := (hW e).integrable k
    have h2 := (hW e).le k
    have e1 : (fun η => |Retain.weight (obstacle β E t η η) e| ^ k) = fun η => W e η ^ k := by
      funext η
      rw [abs_of_nonneg (hW1 e η)]
    rw [e1] at h1 h2
    exact ⟨h1, h2⟩
  have key (q : ℕ) : Integrable (fun η => |burden β E t R z η| ^ q) (shade E ν).toMeasure ∧
      ∫ η, |burden β E t R z η| ^ q ∂(shade E ν).toMeasure ≤ 3 ^ q * mW (6 * q) + 1 := by
    rcases q with _ | k
    · simp only [pow_zero]
      refine ⟨integrable_const _, ?_⟩
      rw [integral_const, probReal_univ, one_smul]
      linarith [h0 (6 * 0)]
    let F (η : SpinConfiguration N) : ℝ :=
      (3:ℝ) ^ k / (R:ℝ) ^ 3 * ∑ e ∈ B, W e η ^ (6 * (k + 1))
    have hF : Integrable F (shade E ν).toMeasure :=
      (integrable_finsetSum _ fun e _ => (hWi _ e).1).const_mul _
    have hle (η) : |burden β E t R z η| ^ (k + 1) ≤ F η := by
      have h1 := sum_pow_le B (w := fun _ => (1:ℝ)) (z := fun e => (W e η ^ 2) ^ 3) (fun _ => one_pos)
        (fun e => by positivity) k
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, one_pow, div_one] at h1
      rw [abs_of_nonneg (burden_nonneg β E t R z η)]
      change ((∑ e ∈ B, (W e η ^ 2) ^ 3) / (R:ℝ) ^ 3) ^ (k + 1) ≤ _
      rw [div_pow, div_le_iff₀ (by positivity)]
      have h2 : (B.card : ℝ) ^ k ≤ (3 * (R:ℝ) ^ 3) ^ k :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (card_tile_bonds R z) k
      refine h1.trans ((mul_le_mul_of_nonneg_right h2 (Finset.sum_nonneg fun e _ => by positivity)).trans_eq ?_)
      have e1 : ∑ e ∈ B, ((W e η ^ 2) ^ 3) ^ (k + 1) = ∑ e ∈ B, W e η ^ (6 * (k + 1)) :=
        Finset.sum_congr rfl fun e _ => by
          rw [← pow_mul, ← pow_mul]
          congr 1
          ring
      rw [e1]
      simp only [F]
      rw [mul_pow, pow_succ ((R:ℝ) ^ 3)]
      field_simp
    have hm : AEStronglyMeasurable (fun η => |burden β E t R z η| ^ (k + 1)) (shade E ν).toMeasure :=
      ((measurable_burden h R z).abs.pow_const _).aestronglyMeasurable
    have hi := hF.mono' hm (.of_forall fun η => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hle η)
    refine ⟨hi, (integral_mono hi hF hle).trans ?_⟩
    simp only [F]
    rw [integral_const_mul, integral_finsetSum _ fun e _ => (hWi _ e).1]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ _ fun e _ => (hWi _ e).2)
      (by positivity)).trans ?_
    rw [nsmul_eq_mul]
    have h3 := mul_le_mul_of_nonneg_right (card_tile_bonds R z) (h0 (6 * (k + 1)))
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_
    have e2 : (3:ℝ) ^ k / (R:ℝ) ^ 3 * (3 * (R:ℝ) ^ 3 * mW (6 * (k + 1))) =
        3 ^ (k + 1) * mW (6 * (k + 1)) := by
      field_simp
      ring
    rw [e2]
    linarith
  exact ⟨(measurable_burden h R z).aestronglyMeasurable, fun q => (key q).1, fun q => (key q).2⟩

/-- The contribution of the tiles with large weights. -/
theorem exists_heavy_tile (h : HasRetainedSet β E ν t) (m₀ : ℕ → ℝ) (q : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ V : Site → SpinConfiguration N → ℝ, (∀ x, Moderate (shade E ν).toMeasure m₀ (V x)) →
      ∀ R : ℕ, 1 ≤ R → ∀ (ε Λ : ℝ), 1 ≤ ε * R → 0 < Λ → ∀ (z : Site) (i : Fin 3) (s : ℝ),
        Integrable (fun η => (∑ x ∈ slab ((R:ℤ) • z) R i s (ε * R),
          moved β E t η (fun x => V x η) x ^ 2) / (R:ℝ) ^ 3 * (burden β E t R z η / Λ ^ 3) ^ q)
            (shade E ν).toMeasure ∧
        ∫ η, (∑ x ∈ slab ((R:ℤ) • z) R i s (ε * R), moved β E t η (fun x => V x η) x ^ 2) /
          (R:ℝ) ^ 3 * (burden β E t R z η / Λ ^ 3) ^ q ∂(shade E ν).toMeasure ≤
            C * ε / (Λ ^ 3) ^ q := by
  obtain ⟨c, B, hn⟩ := exists_nearby h
  obtain ⟨mB, hB⟩ := exists_burden_moderate h
  let μ := (shade E ν).toMeasure
  let mM := Compact.moved c B m₀
  let K := √(max (mM 4) 0) * √(max (mB (2 * q)) 0)
  refine ⟨3 * K, by positivity, fun V hV R hR ε Λ hε hΛ z i s => ?_⟩
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  have hR3 : (0:ℝ) < (R:ℝ) ^ 3 := by positivity
  let v (x : Site) (η : SpinConfiguration N) := V (agent (obstacle β E t η η) x) η
  have hv (x) : Moderate μ mM (v x) := hn.moderate hV x
  let A (η : SpinConfiguration N) := burden β E t R z η
  have hA : Moderate μ mB A := hB R hR z
  have hA0 (η) : 0 ≤ A η := burden_nonneg β E t R z η
  have hv2 (x) : MemLp (fun η => v x η ^ 2) 2 μ := by
    refine (memLp_two_iff_integrable_sq ((hv x).measurable.pow 2)).mpr (((hv x).integrable 4).congr
      (.of_forall fun η => ?_))
    change |v x η| ^ 4 = (v x η ^ 2) ^ 2
    rw [← pow_mul, Even.pow_abs (by decide)]
  have hA2 : MemLp (fun η => A η ^ q) 2 μ := by
    refine (memLp_two_iff_integrable_sq (hA.measurable.pow q)).mpr ((hA.integrable (2 * q)).congr
      (.of_forall fun η => ?_))
    change |A η| ^ (2 * q) = (A η ^ q) ^ 2
    rw [abs_of_nonneg (hA0 η), ← pow_mul, mul_comm]
  have hterm (x) : Integrable (fun η => v x η ^ 2 * A η ^ q) μ ∧
      ∫ η, v x η ^ 2 * A η ^ q ∂μ ≤ K := by
    refine ⟨(hv2 x).integrable_mul hA2, ?_⟩
    have h1 := Compact.integral_mul_le (hv2 x) hA2
    have e1 : (fun η => |v x η ^ 2 * A η ^ q|) = fun η => v x η ^ 2 * A η ^ q := by
      funext η
      exact abs_of_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (hA0 η) q))
    rw [e1] at h1
    refine h1.trans (mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _))
    · refine le_trans (le_of_eq (integral_congr_ae (.of_forall fun η => ?_)))
        (((hv x).le 4).trans (le_max_left _ _))
      change (v x η ^ 2) ^ 2 = |v x η| ^ 4
      rw [← pow_mul, Even.pow_abs (by decide)]
    · refine le_trans (le_of_eq (integral_congr_ae (.of_forall fun η => ?_)))
        ((hA.le (2 * q)).trans (le_max_left _ _))
      change (A η ^ q) ^ 2 = |A η| ^ (2 * q)
      rw [abs_of_nonneg (hA0 η), ← pow_mul, mul_comm]
  have e2 : (fun η => (∑ x ∈ slab ((R:ℤ) • z) R i s (ε * R),
      moved β E t η (fun x => V x η) x ^ 2) / (R:ℝ) ^ 3 * (burden β E t R z η / Λ ^ 3) ^ q) =
        fun η => ((R:ℝ) ^ 3)⁻¹ * ((Λ ^ 3) ^ q)⁻¹ *
          ∑ x ∈ slab ((R:ℤ) • z) R i s (ε * R), v x η ^ 2 * A η ^ q := by
    funext η
    rw [← Finset.sum_mul, div_pow]
    change (∑ x ∈ _, v x η ^ 2) / _ * (A η ^ q / _) = _
    ring
  rw [e2]
  have hi := integrable_finsetSum (slab ((R:ℤ) • z) R i s (ε * R)) fun x _ => (hterm x).1
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun x _ => (hterm x).1]
  have hcard : ((slab ((R:ℤ) • z) R i s (ε * R)).card : ℝ) ≤ 3 * ε * (R:ℝ) ^ 3 := by
    refine (Geometry.slab_card hR (by linarith : 0 ≤ ε * R) s).trans ?_
    have h1 : 2 * (ε * R) + 1 ≤ 3 * (ε * R) := by linarith
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (by ring)
  have hK : 0 ≤ K := by positivity
  refine (mul_le_mul_of_nonneg_left ((Finset.sum_le_card_nsmul _ _ _ fun x _ => (hterm x).2).trans
    ((nsmul_eq_mul _ _).le.trans (mul_le_mul_of_nonneg_right hcard hK))) (by positivity)).trans_eq ?_
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip
end
