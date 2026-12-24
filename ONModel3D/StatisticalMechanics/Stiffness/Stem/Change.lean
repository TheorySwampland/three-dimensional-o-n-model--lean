module

public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Uniform
public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Pairwise
public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Power
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The mean change of the costs of the conditional means under a cheap law. A step
is paid by the free distance and by two amplitudes, and all pairs of points in a
box are paid by the long steps and the unit steps, continuity/stem.md
section 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem

open Filter MeasureTheory PhaseDiagram
open Color (amplitude)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β K : ℝ} {ν P : ProbabilityMeasure (SpinConfiguration N)} {p : SpinSpace N}

theorem IsCheap.integrable (h : IsCheap ν K P) {F : SpinConfiguration N → ℝ}
    (hF : Integrable F ν.toMeasure) : Integrable F P.toMeasure :=
  (hF.smul_measure ENNReal.ofReal_ne_top).mono_measure h

theorem spontaneous_pos (hν : IsPhase β ν) (h : 0 < ⟪p, magnetization ν⟫_ℝ) :
    0 < spontaneousMagnetization N β := by
  rw [← hν.length]
  refine norm_pos_iff.mpr fun h0 => ?_
  rw [h0, inner_zero_right] at h
  exact lt_irrefl _ h

/-- The mean change of the cost along one step under a cheap law. -/
theorem integral_change_le (hN : 2 ≤ N.val) (hβ : 0 < β) (hν : IsPhase β ν) (hp : ‖p‖ = 1)
    (hu : 0 < ⟪p, magnetization ν⟫_ℝ) (hP : IsCheap ν K P) {T : ℝ}
    (hi : ∀ x, Integrable (fun σ => toll (amplitude p σ) x) P.toMeasure)
    (hT : ∀ S : Finset Site, ∑ x ∈ S, ∫ σ, toll (amplitude p σ) x ∂P.toMeasure ≤
      T * S.card + 2 * K) (k : Fin 3) (n : ℕ) (Q : Finset Site) :
    ∫ σ, sweep (depth β (amplitude p σ)) Q (Pi.single k (n : ℤ)) ∂P.toMeasure ≤
      ∑ x ∈ Q, ∫ σ, distance β (amplitude p σ) x (x + Pi.single k (n : ℤ)) ∂P.toMeasure +
        2 * (T * Q.card + 2 * K) := by
  have hd (x : Site) : Integrable (fun σ => depth β (amplitude p σ) x) P.toMeasure :=
    hP.integrable (integrable_depth hN hβ hν (u := unitSpin p hp) hu x)
  have hs (x : Site) := integrable_step hN hβ hν.gibbs hP hp x k n
  have hj (x y : Site) : Integrable (fun σ => |depth β (amplitude p σ) x -
      depth β (amplitude p σ) y|) P.toMeasure := ((hd x).sub (hd y)).abs
  have h1 (x : Site) : ∫ σ, |depth β (amplitude p σ) (x + Pi.single k (n : ℤ)) -
      depth β (amplitude p σ) x| ∂P.toMeasure ≤
        ∫ σ, distance β (amplitude p σ) x (x + Pi.single k (n : ℤ)) ∂P.toMeasure +
          ∫ σ, toll (amplitude p σ) x ∂P.toMeasure +
            ∫ σ, toll (amplitude p σ) (x + Pi.single k (n : ℤ)) ∂P.toMeasure := by
    have h0 : Integrable (fun σ => distance β (amplitude p σ) x (x + Pi.single k (n : ℤ)) +
        toll (amplitude p σ) x) P.toMeasure := (hs x).add (hi x)
    rw [← integral_add (hs x) (hi x), ← integral_add h0 (hi _)]
    refine integral_mono_ae (hj _ _) (h0.add (hi _)) ?_
    filter_upwards [hP.absolutelyContinuous (ae_regular hN hβ hν (u := unitSpin p hp) hu)] with σ hσ
    rw [abs_sub_comm]
    exact abs_depth_sub_le hβ hσ.1 (hσ.2 0) _ _
  have h2 := hT (Q.image (· + Pi.single k (n : ℤ)))
  rw [Finset.sum_image fun a _ b _ h => add_right_cancel h,
    Finset.card_image_of_injective _ (add_left_injective _)] at h2
  have h3 := Finset.sum_le_sum fun x (_ : x ∈ Q) => h1 x
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h3
  simp only [sweep]
  rw [integral_finsetSum _ fun x _ => hj _ _]
  linarith only [h2, h3, hT Q]

/-- The mean difference at all pairs of points of a box under a cheap law. -/
theorem integral_pairs_le (hN : 2 ≤ N.val) (hβ : 0 < β) (hν : IsPhase β ν) (hp : ‖p‖ = 1)
    (hu : 0 < ⟪p, magnetization ν⟫_ℝ) (hP : IsCheap ν K P) (c : Site) (R : ℕ) {n : ℕ} (hn : 1 ≤ n)
    {δ C : ℝ} (hlong : ∀ k, ∫ σ, sweep (depth β (amplitude p σ)) (move c (box (3 * R)))
      (Pi.single k (n : ℤ)) ∂P.toMeasure ≤ δ * n * (move c (box (3 * R))).card)
    (hunit : ∀ k, ∫ σ, sweep (depth β (amplitude p σ)) (move c (box (3 * R)))
      (Pi.single k 1) ∂P.toMeasure ≤ C * (move c (box (3 * R))).card) (hδ : 0 ≤ δ) (hC : 0 ≤ C) :
    ∫ σ, ∑ x ∈ move c (box R), ∑ y ∈ move c (box R),
      |depth β (amplitude p σ) x - depth β (amplitude p σ) y| ∂P.toMeasure ≤
        648 * (move c (box R)).card ^ 2 * (2 * δ * R + n * C) := by
  have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hd (x : Site) : Integrable (fun σ => depth β (amplitude p σ) x) P.toMeasure :=
    hP.integrable (integrable_depth hN hβ hν (u := unitSpin p hp) hu x)
  have hw (A : Finset Site) (v : Site) :
      Integrable (fun σ => sweep (depth β (amplitude p σ)) A v) P.toMeasure :=
    integrable_finsetSum _ fun x _ => ((hd _).sub (hd _)).abs
  set A := move c (box (3 * R)) with hA
  have hf (k : Fin 3) : Integrable (fun σ => fare (depth β (amplitude p σ)) A R n k) P.toMeasure :=
    ((hw A _).const_mul _).add ((hw A _).const_mul _)
  have h1 : ∫ σ, ∑ x ∈ move c (box R), ∑ y ∈ move c (box R),
      |depth β (amplitude p σ) x - depth β (amplitude p σ) y| ∂P.toMeasure ≤
        ∫ σ, (box (2 * R)).card * ∑ k, fare (depth β (amplitude p σ)) A R n k ∂P.toMeasure :=
    integral_mono (integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
      ((hd _).sub (hd _)).abs) ((integrable_finsetSum _ fun k _ => hf k).const_mul _)
        fun σ => sum_pairs_le _ c R hn
  rw [integral_const_mul, integral_finsetSum _ fun k _ => hf k] at h1
  have h2 (k : Fin 3) : ∫ σ, fare (depth β (amplitude p σ)) A R n k ∂P.toMeasure ≤
      (2 * δ * R + n * C) * A.card := by
    simp only [fare]
    rw [integral_add ((hw A _).const_mul _) ((hw A _).const_mul _), integral_const_mul,
      integral_const_mul]
    have h3 := mul_le_mul_of_nonneg_left (hlong k) (show (0:ℝ) ≤ 2 * R / n by positivity)
    have h4 := mul_le_mul_of_nonneg_left (hunit k) hn0.le
    have h5 : 2 * (R:ℝ) / n * (δ * n * A.card) = 2 * δ * R * A.card := by field_simp
    rw [h5] at h3
    linarith only [h3, h4]
  have h3 : ∑ k, ∫ σ, fare (depth β (amplitude p σ)) A R n k ∂P.toMeasure ≤
      3 * ((2 * δ * R + n * C) * A.card) := by
    refine (Finset.sum_le_sum fun k _ => h2 k).trans_eq ?_
    simp
  refine h1.trans ((mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)).trans ?_)
  rw [hA, ball_card, ball_card, Pressure.box_card]
  push_cast
  have hR : (0:ℝ) ≤ R := Nat.cast_nonneg R
  have h6 : (2 * (2 * (R:ℝ)) + 1) ^ 3 ≤ (2 * (2 * R + 1)) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith only) 3
  have h7 : (2 * (3 * (R:ℝ)) + 1) ^ 3 ≤ (3 * (2 * R + 1)) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith only) 3
  have h8 := mul_le_mul h6 h7 (by positivity) (by positivity)
  have h9 := mul_le_mul_of_nonneg_right h8 (show 0 ≤ 3 * (2 * δ * R + n * C) by positivity)
  linarith only [h9]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem
end
