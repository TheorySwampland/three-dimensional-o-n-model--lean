module

public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Change
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! An event of probability exp (-P r) cannot make the costs of the conditional
means differ by order r in the mean over the pairs of points in a box of size
r, continuity/stem.md (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem

open Filter MeasureTheory PhaseDiagram
open Color (amplitude)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {p : SpinSpace N}

/-- The cost of an event is small against the volume of a large box. -/
theorem eventually_cost_le {L Q κ : ℝ} (hL : 0 < L) (hκ : 0 < κ) :
    ∀ᶠ r : ℝ in atTop, Q * r ≤ κ * (2 * ((3 * ⌊L * r⌋₊ : ℕ) : ℝ) + 1) ^ 3 := by
  filter_upwards [eventually_ge_atTop (max 1 (Q / (κ * L ^ 3)))] with r hr
  have h1 : 1 ≤ r := (le_max_left _ _).trans hr
  have h2 : Q ≤ κ * L ^ 3 * r := by
    have := (div_le_iff₀ (by positivity)).mp ((le_max_right _ _).trans hr)
    linarith only [this]
  have h3 : L * r ≤ 2 * ((3 * ⌊L * r⌋₊ : ℕ) : ℝ) + 1 := by
    have h4 := (Nat.lt_floor_add_one (L * r)).le
    push_cast
    linarith only [h4, (Nat.cast_nonneg ⌊L * r⌋₊ : (0:ℝ) ≤ _)]
  have h5 : (L * r) ^ 3 ≤ (2 * ((3 * ⌊L * r⌋₊ : ℕ) : ℝ) + 1) ^ 3 :=
    pow_le_pow_left₀ (by positivity) h3 3
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h5 hκ.le)
  calc Q * r ≤ κ * L ^ 3 * r * r := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ ≤ κ * L ^ 3 * r * r * r := le_mul_of_one_le_right (by positivity) h1
    _ = κ * (L * r) ^ 3 := by ring

theorem tendsto_radius {L : ℝ} (hL : 0 < L) : Tendsto (fun r : ℝ => 3 * ⌊L * r⌋₊) atTop atTop :=
  tendsto_atTop_mono (fun r => Nat.le_mul_of_pos_left _ (by norm_num))
    (tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop hL))

/-- The costs of the conditional means are flat under every event of exponential cost. -/
theorem isFlat (hN : 2 ≤ N.val) (hβ : 0 < β) (hν : IsPhase β ν) (hp : ‖p‖ = 1)
    (hu : 0 < ⟪p, magnetization ν⟫_ℝ) : IsFlat β ν p := by
  refine ⟨integrable_depth hN hβ hν (u := unitSpin p hp) hu, fun L Q ε hL hQ hε => ?_⟩
  have hb := bondCost_nonneg hβ
  obtain ⟨T, hT0, hT⟩ := exists_cheap_toll (N := N) hN hβ.le
  set C := bondCost β + 4 * T + 8 with hC
  have hC0 : 0 < C := by positivity
  set δ := ε / (25920 * L) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨n₀, hn₀⟩ := isSublinear hN hβ (spontaneous_pos hν hu) (δ / 4) (by positivity)
  obtain ⟨n, hn1, hn2, hn3⟩ := ((eventually_ge_atTop n₀).and ((eventually_ge_atTop 1).and
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (C / δ)))).exists
  have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr hn2
  have hnC : C ≤ δ * n := by
    have := (div_le_iff₀ hδ0).mp hn3
    linarith only [this]
  have huni (k : Fin 3) := exists_uniform_step hN hβ hν.gibbs hp k hn2 (ε := δ / 4) (by positivity)
    fun π h1 h2 => (hn₀ n hn1 π h1 h2 p k hp).2
  choose κ hκ R₀ huni using huni
  have hev : ∀ᶠ r : ℝ in atTop, (∀ k, Q * r ≤ κ k * (2 * ((3 * ⌊L * r⌋₊ : ℕ) : ℝ) + 1) ^ 3) ∧
      (∀ k, R₀ k ≤ 3 * ⌊L * r⌋₊) ∧ Q * r ≤ 1 * (2 * ((3 * ⌊L * r⌋₊ : ℕ) : ℝ) + 1) ^ 3 ∧
        1296 * n * C / ε ≤ r ∧ 0 < r :=
    (eventually_all.mpr fun k => eventually_cost_le hL (hκ k)).and
      ((eventually_all.mpr fun k => (tendsto_radius hL).eventually_ge_atTop (R₀ k)).and
        ((eventually_cost_le hL one_pos).and ((eventually_ge_atTop _).and (eventually_gt_atTop 0))))
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.mp hev
  refine ⟨r₀, fun r hr c A hA hPA => ?_⟩
  obtain ⟨h1, h2, h3, h4, hr0⟩ := hr₀ r hr
  have hA0 : 0 < ν.toMeasure.real A := (Real.exp_pos _).trans_le hPA
  have hP := isCheap_under hA0 hPA
  set P := under ν A hA0
  have hK : 0 ≤ Q * r := by positivity
  have htoll := hT ν P (Q * r) hν.gibbs hP p hp
  have hcard : ((move c (box (3 * ⌊L * r⌋₊))).card : ℝ) = (2 * ((3 * ⌊L * r⌋₊ : ℕ) : ℝ) + 1) ^ 3 := by
    rw [ball_card]
    push_cast
    rfl
  rw [← hcard, one_mul] at h3
  have hlong (k : Fin 3) : ∫ σ, sweep (depth β (amplitude p σ)) (move c (box (3 * ⌊L * r⌋₊)))
      (Pi.single k (n : ℤ)) ∂P.toMeasure ≤ 2 * δ * n * (move c (box (3 * ⌊L * r⌋₊))).card := by
    have h5 := integral_change_le hN hβ hν hp hu hP (htoll ∅).1 (fun S => (htoll S).2) k n
      (move c (box (3 * ⌊L * r⌋₊)))
    have h6 := huni k _ (h2 k) c _ P hK (h1 k) hP
    have h7 := mul_le_mul_of_nonneg_right hnC (Nat.cast_nonneg (α := ℝ)
      (move c (box (3 * ⌊L * r⌋₊))).card)
    have h8 := mul_nonneg hb (Nat.cast_nonneg (α := ℝ) (move c (box (3 * ⌊L * r⌋₊))).card)
    have h9 := mul_nonneg hT0 (Nat.cast_nonneg (α := ℝ) (move c (box (3 * ⌊L * r⌋₊))).card)
    rw [hC] at h7
    linarith only [h3, h5, h6, h7, h8, h9]
  have hunit (k : Fin 3) : ∫ σ, sweep (depth β (amplitude p σ)) (move c (box (3 * ⌊L * r⌋₊)))
      (Pi.single k 1) ∂P.toMeasure ≤ C * (move c (box (3 * ⌊L * r⌋₊))).card := by
    have h5 := integral_change_le hN hβ hν hp hu hP (htoll ∅).1 (fun S => (htoll S).2) k 1
      (move c (box (3 * ⌊L * r⌋₊)))
    have h6 (x : Site) : ∫ σ, distance β (amplitude p σ) x (x + Pi.single k ((1:ℕ) : ℤ)) ∂P.toMeasure ≤
        bondCost β + ∫ σ, toll (amplitude p σ) x ∂P.toMeasure +
          ∫ σ, toll (amplitude p σ) (x + Pi.single k 1) ∂P.toMeasure := by
      have hi := (htoll ∅).1
      have h0 : Integrable (fun σ => bondCost β + toll (amplitude p σ) x) P.toMeasure :=
        (integrable_const _).add (hi x)
      have h7 : ∫ σ, (bondCost β + toll (amplitude p σ) x) ∂P.toMeasure =
          bondCost β + ∫ σ, toll (amplitude p σ) x ∂P.toMeasure := by
        rw [integral_add (integrable_const _) (hi x), integral_const, probReal_univ, one_smul]
      rw [← h7, ← integral_add h0 (hi _)]
      refine integral_mono_ae (integrable_step hN hβ hν.gibbs hP hp x k 1) (h0.add (hi _)) ?_
      filter_upwards [hP.absolutelyContinuous (ae_inner hβ.le hν.gibbs hp)] with σ hσ
      exact distance_step hβ hσ x k
    have h7 := Finset.sum_le_sum fun x (_ : x ∈ move c (box (3 * ⌊L * r⌋₊))) => h6 x
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h7
    have h8 := (htoll (move c (box (3 * ⌊L * r⌋₊)))).2
    have h9 := (htoll ((move c (box (3 * ⌊L * r⌋₊))).image (· + Pi.single k 1))).2
    rw [Finset.sum_image fun a _ b _ h => add_right_cancel h,
      Finset.card_image_of_injective _ (add_left_injective _)] at h9
    rw [Nat.cast_one] at h5
    rw [Nat.cast_one] at h7
    rw [hC]
    linarith only [h3, h5, h7, h8, h9]
  have hmain := integral_pairs_le hN hβ hν hp hu hP c ⌊L * r⌋₊ hn2 hlong hunit (by positivity) hC0.le
  have hd (x y : Site) : Integrable (fun σ => |depth β (amplitude p σ) x -
      depth β (amplitude p σ) y|) P.toMeasure := by
    have h5 := integrable_depth hN hβ hν (u := unitSpin p hp) hu
    exact (hP.integrable ((h5 x).sub (h5 y))).abs
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hd x y] at hmain
  simp only [integral_under hA0, ← Finset.mul_sum]
  have h5 : ∑ x ∈ move c (box ⌊L * r⌋₊), ∑ y ∈ move c (box ⌊L * r⌋₊),
      ∫ σ, |depth β (amplitude p σ) x - depth β (amplitude p σ) y| ∂P.toMeasure ≤
        ε * r * (box ⌊L * r⌋₊).card ^ 2 := by
    refine (Finset.sum_le_sum fun x _ => (integral_finsetSum _ fun y _ => hd x y).ge).trans
      (hmain.trans ?_)
    rw [move, Finset.card_map]
    have h6 : (⌊L * r⌋₊ : ℝ) ≤ L * r := Nat.floor_le (by positivity)
    have h7 : 648 * (2 * (2 * δ) * (⌊L * r⌋₊ : ℝ) + n * C) ≤ ε * r := by
      have h8 : 648 * (2 * (2 * δ)) * (L * r) ≤ ε * r / 2 := by
        have h11 : 25920 * δ * L = ε := by
          rw [hδ]
          field_simp
        have h12 : 648 * (2 * (2 * δ)) * (L * r) = 25920 * δ * L * r / 10 := by ring
        rw [h12, h11]
        linarith only [mul_pos hε hr0]
      have h9 := (div_le_iff₀ hε).mp h4
      have h10 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 648 * (2 * (2 * δ)) by positivity)
      linarith only [h8, h9, h10]
    have h8 := mul_le_mul_of_nonneg_right h7 (sq_nonneg ((box ⌊L * r⌋₊).card : ℝ))
    linarith only [h8]
  exact (mul_le_mul_of_nonneg_left h5 hA0.le).trans_eq (mul_comm _ _)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem
end
