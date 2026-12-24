module

public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Raise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The moments of the potential in the boxes of the scale. The paths carry a moment to
the retained set, the spatial energy bounds a slightly higher moment there by a
small multiple of the given one, and the inequality closes,
continuity/scalar-variance/potential.md section 4. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open MeasureTheory Function Set Filter ProbabilityTheory
open Color hiding climb rise excess
open Mark (Axes)
open Retain (HasRetainedSet)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Classical Topology ENNReal

variable {N : ℕ+} {β t R : ℝ} {E : Axes N} {x y z : Site} {n : ℕ}
  {Q : Finset Site} {g : Site → ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem sum_move_move (f : Site → ℝ≥0∞) (z : Site) (m l : ℕ) :
    ∑ x ∈ move z (box m), ∑ y ∈ move x (box l), f y =
      ∑ k ∈ box l, ∑ y ∈ move (z + k) (box m), f y := by
  have h (x : Site) (S : Finset Site) : ∑ y ∈ move x S, f y = ∑ k ∈ S, f (x + k) :=
    Finset.sum_map _ _ _
  simp only [h]
  rw [move, Finset.sum_map, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  exact congrArg f (add_right_comm z j k)

theorem size_eq (d : ℕ) : ((box (d + 2)).card : ℝ≥0∞) = ENNReal.ofReal (size d) := by
  rw [← ENNReal.ofReal_natCast]
  refine congrArg ENNReal.ofReal ?_
  have h := card_ball 0 (d + 2)
  rw [show (move 0 (box (d + 2))).card = (box (d + 2)).card from Finset.card_map _] at h
  rw [h, size]

/-- The total weight of the boxes, with the numbers of their sites. -/
theorem weight_ne_top (hβ : 0 ≤ β) (C : ℝ) {c ρ : ℝ} (hc : 0 < c) (hρ : 1 < ρ) :
    ∑' d : ℕ, ENNReal.ofReal (rungs β C c ρ d) * (1 + ENNReal.ofReal (size d)) ≠ ∞ := by
  have hs := (summable_rungs hβ C hc hρ 3).mul_left 2
  have h0 (d : ℕ) := rungs_nonneg hβ C c ρ d
  have h1 (d : ℕ) : (1:ℝ) ≤ size d := one_le_size d
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑' d : ℕ,
    2 * ((2 * ((d:ℝ) + 1) + 5) ^ 3 * rungs β C c ρ d))) ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (fun d => by have := h0 d; positivity) hs]
  refine tsum_le_tsum fun d => ?_
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (zero_le_one.trans (h1 d)),
    ← ENNReal.ofReal_mul (h0 d)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : size d ≤ (2 * ((d:ℝ) + 1) + 5) ^ 3 := by
    unfold size
    push_cast
    gcongr ?_ ^ 3
    linarith
  have h3 : 1 + size d ≤ 2 * (2 * ((d:ℝ) + 1) + 5) ^ 3 := by linarith [h1 d]
  calc _ ≤ rungs β C c ρ d * (2 * (2 * ((d:ℝ) + 1) + 5) ^ 3) :=
        mul_le_mul_of_nonneg_left h3 (h0 d)
    _ = _ := by ring

/-- The moment at one site is paid by the bills in all boxes, in every box. -/
theorem heap_le_weight (h : Walks β E ν) (hβ : 0 < β)
    (hi : ∀ᵐ η ∂(shade E ν).toMeasure, η ∈ inner β E) (hs : Retain.IsStationary β E t) {C c : ℝ}
    (hb : Blocks β E ν t C c) (hc : 0 < c) (hR : R ≠ 0) (hg : ∀ x, 0 ≤ g x) (a n : ℕ)
    {X : ℝ≥0∞} (hX : ∀ z, ∑ y ∈ move z (box n), bill β E ν t (lift (a + 1))
      (value fun y η => pot β R E Q g y η ^ (a + 1))
      (value fun y η => (a + 1 : ℕ) * pot β R E Q g y η ^ a * push β R E Q g y η) y ≤ X) :
    heap β R E ν Q g (a + 1) n ≤ (∑' d : ℕ, ENNReal.ofReal (rungs β C c (lift (a + 1)) d) *
      (1 + ENNReal.ofReal (size d))) * ((box n).card + X) := by
  have hρ := (lift_bounds (a := a + 1) (by omega)).1
  have hum := measurable_pot hβ.le R E Q g
  have hpm := measurable_push hβ.le R E Q g
  have hu0 := pot_nonneg (Q := Q) hβ.le hg R E
  have hs0 := push_nonneg β R E Q g
  refine iSup_le fun z => ?_
  have hsite (x : Site) := h.value_le_bills hβ hi hs hb hc hρ
    (fun y => (solves_pot (E := E) (Q := Q) hβ.le hg hR y).power hβ.le hu0 a)
    (fun y => (hum y).pow_const _) (fun y => (((hum y).pow_const a).const_mul _).mul (hpm y))
    (fun y η => pow_nonneg (hu0 y η) _) (fun y η => mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (hu0 y η) a)) (hs0 y η))
    (fun y η => pow_le_pow_left₀ (hu0 y η) (pot_le hβ.le hg R E y η) (a + 1)) x
  refine (Finset.sum_le_sum fun x _ => hsite x).trans ?_
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun d => ?_
  dsimp only
  rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_move_move, Finset.sum_const, nsmul_eq_mul,
    mul_one, show (move z (box n)).card = (box n).card from Finset.card_map _, mul_assoc]
  refine mul_le_mul_right ?_ _
  have h1 : ∑ k ∈ box (d + 2), ∑ y ∈ move (z + k) (box n), bill β E ν t (lift (a + 1))
      (value fun y η => pot β R E Q g y η ^ (a + 1))
      (value fun y η => (a + 1 : ℕ) * pot β R E Q g y η ^ a * push β R E Q g y η) y ≤
        ENNReal.ofReal (size d) * X := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun k _ => hX (z + k)).trans ?_
    rw [nsmul_eq_mul, size_eq]
  refine (add_le_add le_rfl h1).trans ?_
  rw [add_mul, one_mul]
  exact add_le_add le_self_add (mul_le_mul_right le_add_self _)

theorem heap_ne_top (hβ : 0 ≤ β) (R : ℝ) (hg : ∀ x, 0 ≤ g x) (a n : ℕ) :
    heap β R E ν Q g a n ≠ ∞ := by
  let K := (∑ y ∈ Q, g y) / R ^ 2
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top (box n).card)
    (ENNReal.ofReal_ne_top (r := K ^ a))) (iSup_le fun z => ?_)
  rw [← nsmul_eq_mul, ← show (move z (box n)).card = (box n).card from Finset.card_map _]
  refine Finset.sum_le_card_nsmul _ _ _ fun x _ => ?_
  refine (lintegral_mono fun η => (?_ : _ ≤ ENNReal.ofReal (K ^ a))).trans_eq
    ((lintegral_const _).trans (by rw [measure_univ, mul_one]))
  refine (mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr
    (speed_le_one β E x η hβ))).trans (ENNReal.ofReal_le_ofReal ?_)
  exact pow_le_pow_left₀ (pot_nonneg hβ hg R E x η) (pot_le hβ hg R E x η) a

theorem le_two_mul_of_half {X Y : ℝ≥0∞} (hX : X ≠ ∞) (h : X ≤ 2⁻¹ * X + Y) : X ≤ 2 * Y := by
  have h1 : 2⁻¹ * X + 2⁻¹ * X = X := by rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  have h2 : 2⁻¹ * X ≤ Y := by
    refine (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero) hX)).mp ?_
    rwa [h1]
  calc X = 2 * (2⁻¹ * X) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero (by norm_num), one_mul]
    _ ≤ _ := mul_le_mul_right h2 _

/-- The moments of the potential in the boxes of the scale. -/
theorem exists_heap_le (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν)
    (ht : HasRetainedSet β E ν t) {a : ℕ} (ha1 : 1 ≤ a) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ) (Q : Finset Site) (g : Site → ℝ) (n : ℕ), 1 ≤ R → 1 ≤ n →
      (n:ℝ) ≤ L * R → (∀ y, g y ∈ Icc (0:ℝ) 1) → Q ⊆ box n →
        heap β R E ν Q g (a + 1) n ≤ ENNReal.ofReal C * (box n).card := by
  have h := walks hβ hν ha
  have hi := ae_inner hβ hν ha
  obtain ⟨C₀, c, hc, hb⟩ := ht.small
  obtain ⟨hρ, _, hbρ⟩ := lift_bounds (a := a + 1) (by omega)
  let Ω := ∑' d : ℕ, ENNReal.ofReal (rungs β C₀ c (lift (a + 1)) d) * (1 + ENNReal.ofReal (size d))
  have hΩ : Ω ≠ ∞ := weight_ne_top hβ.le C₀ hc hρ
  let W := Ω.toReal
  have hW : 0 ≤ W := ENNReal.toReal_nonneg
  obtain ⟨F, hF, hfuel⟩ := exists_fuel_le (E := E) hβ hν ha (a := a + 1) (by omega)
  let ε := 1 / (4 * (W + 1) * (L ^ 2 * F + 1))
  have hε : 0 < ε := by positivity
  let δ := 1 / (4 * (W + 1))
  have hδ : 0 < δ := by positivity
  let b : ℝ := ((a + 1 : ℕ) : ℝ) + 1/4
  let p : ℝ := ((a + 1 : ℕ) : ℝ) + 1/2
  have ha2 : (2:ℝ) ≤ ((a + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ a + 1 by omega)
  obtain ⟨K, hK, hkept⟩ := exists_kept_le h hβ hi ht (b := b) (p := p) (ε := ε)
    (m := 4 * (a + 1) + 1) (by simp only [b]; linarith) (by simp only [b, p]; linarith)
      (by simp only [p]; linarith) (by simp only [b, p]; push_cast; ring) hε
  obtain ⟨D, hD, hloss⟩ := exists_loss_le (E := E) hβ hν ha a hδ
  let q := ε * L ^ 2 * F
  have hq : 0 ≤ q := by positivity
  refine ⟨2 * (W * (1 + q + K + D)), by positivity, fun R Q g n hR hn hnR hg hQ => ?_⟩
  have hR0 : 0 < R := by linarith
  have hg0 : ∀ x, 0 ≤ g x := fun x => (hg x).1
  have hu0 := pot_nonneg (Q := Q) hβ.le hg0 R E
  set X := heap β R E ν Q g (a + 1) n with hX
  have hbill (z : Site) : ∑ y ∈ move z (box n), bill β E ν t (lift (a + 1))
      (value fun y η => pot β R E Q g y η ^ (a + 1))
      (value fun y η => (a + 1 : ℕ) * pot β R E Q g y η ^ a * push β R E Q g y η) y ≤
        (ENNReal.ofReal q * (X + (box n).card) + (box n).card * ENNReal.ofReal K) +
          (ENNReal.ofReal δ * X + (box n).card * ENNReal.ofReal D) := by
    simp only [bill]
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · have h1 : (fun w : State N => value (fun y η => pot β R E Q g y η ^ (a + 1)) w ^
          lift (a + 1)) = fun w => ENNReal.ofReal (pot β R E Q g w.1 w.2) ^ b := funext fun w => by
        rw [value, ENNReal.ofReal_pow (hu0 _ _), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, hbρ]
      rw [h1]
      refine (hkept R Q g hR0.ne' hg0 z n hn).trans (add_le_add ?_ (le_of_eq ?_))
      · refine (mul_le_mul_right (hfuel R Q g n hR0 hg hQ) _).trans ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        have h2 : (n:ℝ) ^ 2 ≤ L ^ 2 * R ^ 2 := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (Nat.cast_nonneg n) hnR 2
        calc ε * (n:ℝ) ^ 2 * (F / R ^ 2) ≤ ε * (L ^ 2 * R ^ 2) * (F / R ^ 2) := by gcongr
          _ = q := by simp only [q]; field_simp
      · rw [show (move z (box n)).card = (box n).card from Finset.card_map _]
    · refine (Finset.sum_le_sum fun y _ => hloss R Q g y hR hg).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
        show (move z (box n)).card = (box n).card from Finset.card_map _]
      exact add_le_add (mul_le_mul_right (le_iSup (fun z => ∑ x ∈ move z (box n),
        weighed β R E ν Q g (a + 1) x) z) _) le_rfl
  have hmain := heap_le_weight h hβ hi ht.stationary hb hc hR0.ne' hg0 a n hbill
  rw [← hX] at hmain
  have hsmall : W * (q + δ) ≤ 1 / 2 := by
    have h1 : W * q ≤ 1 / 4 := by
      have h2 : q ≤ 1 / (4 * (W + 1)) := by
        have h3 : q = 1 / (4 * (W + 1)) * ((L ^ 2 * F) / (L ^ 2 * F + 1)) := by
          simp only [q, ε]
          field_simp
        rw [h3]
        exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
      calc W * q ≤ W * (1 / (4 * (W + 1))) := mul_le_mul_of_nonneg_left h2 hW
        _ = 1 / 4 * (W / (W + 1)) := by field_simp
        _ ≤ 1 / 4 * 1 := by gcongr; exact (div_le_one (by positivity)).mpr (by linarith)
        _ = _ := mul_one _
    have h4 : W * δ ≤ 1 / 4 := by
      calc W * δ = 1 / 4 * (W / (W + 1)) := by simp only [δ]; field_simp
        _ ≤ 1 / 4 * 1 := by gcongr; exact (div_le_one (by positivity)).mpr (by linarith)
        _ = _ := mul_one _
    linarith
  have hhalf : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hW' : Ω = ENNReal.ofReal W := (ENNReal.ofReal_toReal hΩ).symm
  have hfinal : X ≤ 2⁻¹ * X + ENNReal.ofReal (W * (1 + q + K + D)) * (box n).card := by
    refine hmain.trans ?_
    change Ω * _ ≤ _
    rw [hW']
    calc _ = ENNReal.ofReal W * (ENNReal.ofReal q + ENNReal.ofReal δ) * X + ENNReal.ofReal W *
          (1 + ENNReal.ofReal q + ENNReal.ofReal K + ENNReal.ofReal D) * (box n).card := by ring
      _ = ENNReal.ofReal (W * (q + δ)) * X +
          ENNReal.ofReal (W * (1 + q + K + D)) * (box n).card := by
        rw [← ENNReal.ofReal_add hq hδ.le, ← ENNReal.ofReal_mul hW, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add zero_le_one hq, ← ENNReal.ofReal_add (by positivity) hK,
          ← ENNReal.ofReal_add (by positivity) hD, ← ENNReal.ofReal_mul hW]
      _ ≤ _ := by
        refine add_le_add (mul_le_mul_left ?_ _) le_rfl
        rw [← hhalf]
        exact ENNReal.ofReal_le_ofReal hsmall
  refine (le_two_mul_of_half (heap_ne_top hβ.le R hg0 _ n) hfinal).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
