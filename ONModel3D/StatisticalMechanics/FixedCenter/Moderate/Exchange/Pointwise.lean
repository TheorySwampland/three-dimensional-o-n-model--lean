module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange.Coin
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange.Price
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange.Frame
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The average over replaced sites and fresh values at one configuration. It is
bounded from below by the increase of the first plane and the prices of the other
planes, research/critical-state/work/moderate.md, section 7.3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange

open MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange splice)
open Large.Plane
open scoped ComplexConjugate

variable {N : ℕ+} {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {u v : E → I} {J : E → ℝ}
  {L : Type} [Fintype L] [DecidableEq L]

/-- The squared radii in one plane of a family. -/
def radii (P : Family N L) (l : L) (σ : I → Spin N) (i : I) : ℝ :=
  planar (P.first l) (P.second l) (σ i)

omit [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L] in
theorem radii_mem (P : Family N L) (l : L) (σ : I → Spin N) (i : I) :
    0 ≤ radii P l σ i ∧ radii P l σ i ≤ 1 := ⟨planar_nonneg _,planar_le_one (P.ne l) _⟩

omit [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L] in
theorem continuous_radii (P : Family N L) (l : L) :
    Continuous fun σ : I → Spin N => radii P l σ := continuous_pi fun i => continuous_planar i

/-- The sum of the increases of all planes. -/
def rise (u v : E → I) (J : E → ℝ) (P : Family N L) (s : E → ℝ) (σ : I → Spin N) : ℝ :=
  ∑ l, tableGain u v J s (radii P l σ)

omit [DecidableEq I] [DecidableEq L] in
theorem continuous_rise (hJ : ∀ e, 0 ≤ J e) (P : Family N L) (s : E → ℝ) :
    Continuous (rise u v J P s) :=
  continuous_finsetSum _ fun l _ => (continuous_tableGain hJ s).comp (continuous_radii P l)

omit [Fintype I] [Fintype L] [DecidableEq L] in
theorem radii_splice (P : Family N L) (l : L) (S : Finset I) (σ y : I → Spin N) (i : I) :
    radii P l (splice S σ y) i = if i ∈ S then radii P l y i else radii P l σ i := by
  by_cases h : i ∈ S <;> simp [radii, splice, h]

omit [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L] in
theorem le_radii_of_safe (P : Family N L) (l : L) {y : I → Spin N} {i : I}
    (h : 0 < safe (y i)) : 1 / (2 * N) ≤ radii P l y i :=
  (le_of_safe h (P.first l)).trans (le_add_of_nonneg_right (sq_nonneg _))

omit [Fintype L] [DecidableEq L] in
/-- A safe replacement on a set of sites, compared with a replacement on a smaller set. -/
theorem gain_le_splice {q c C r : ℝ} (hC : 0 ≤ C) (h0 : 0 ≤ r) (h1 : r ≤ 1) (hc0 : 0 ≤ c)
    (hcr : c ≤ r) (hrN : r ≤ 1 / (2 * N))
    (hst : ∀ y w : I → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ 1) → (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
      (∀ i, c * y i ≤ w i) → ∀ t : E → ℝ, q * tableGain u v J t y ≤
        tableGain u v J (fun e => q * t e) w + C * ∑ i, |w i - y i|)
    (P : Family N L) (l : L) {S R : Finset I} (hSR : S ⊆ R) (σ y : I → Spin N)
    (hy : ∀ i ∈ R, 0 < safe (y i)) (t : E → ℝ) :
    q * tableGain u v J t (S.piecewise (fun _ => r) (radii P l σ)) ≤
      tableGain u v J (fun e => q * t e) (radii P l (splice R σ y)) + C * R.card := by
  let z := S.piecewise (fun _ => r) (radii P l σ)
  let w := radii P l (splice R σ y)
  have hz (i : I) : 0 ≤ z i ∧ z i ≤ 1 := piecewise_mem h0 h1 S (radii_mem P l σ) i
  have hw (i : I) : 0 ≤ w i ∧ w i ≤ 1 := radii_mem P l _ i
  have he {i : I} (hi : i ∉ R) : w i = z i := by
    simp only [w, z]
    rw [radii_splice, ite_eq_right hi,
      Finset.piecewise_eq_of_notMem _ _ _ fun h => hi (hSR h)]
  have hc1 : c ≤ 1 := hcr.trans h1
  refine (hst z w hz hw (fun i => ?_) t).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left ?_ hC) _)
  · by_cases hi : i ∈ R
    · have h2 : r ≤ w i := by
        simp only [w]
        rw [radii_splice, ite_eq_left hi]
        exact hrN.trans (le_radii_of_safe P l (hy i hi))
      exact (mul_le_of_le_one_right hc0 (hz i).2).trans (hcr.trans h2)
    · rw [he hi]
      exact mul_le_of_le_one_left (hz i).1 hc1
  · have h4 : (R.card : ℝ) = ∑ i, if i ∈ R then (1:ℝ) else 0 := by simp
    rw [h4]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ R
    · simp only [hi, ite_true]
      exact abs_le.mpr ⟨by linarith only [(hw i).1, (hz i).2],by linarith only [(hw i).2, (hz i).1]⟩
    · simp only [hi, ite_false]
      rw [he hi, sub_self, abs_zero]

/-- The logarithm of the average is at least the increase of the plane `k` and the prices of
all other planes. -/
theorem le_log_trial (hJ : ∀ e, 0 ≤ J e) {q c C C₁ r D ε Λ A : ℝ} (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁)
    (h0 : 0 ≤ r) (h1 : r ≤ 1) (hc0 : 0 ≤ c) (hcr : c ≤ r) (hrN : r ≤ 1 / (2 * N))
    (hst : ∀ y w : I → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ 1) → (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
      (∀ i, c * y i ≤ w i) → ∀ t : E → ℝ, q * tableGain u v J t y ≤
        tableGain u v J (fun e => q * t e) w + C * ∑ i, |w i - y i|)
    (hst₁ : ∀ y w : I → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ 1) → (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
      (∀ i, c * y i ≤ w i) → ∀ t : E → ℝ, q * q * tableGain u v J t y ≤
        tableGain u v J (fun e => q * q * t e) w + C₁ * ∑ i, |w i - y i|)
    (P : Family N L) (k : L) (j : ℕ) (s : E → ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (hΛ : Λ = C₁ + Fintype.card L * C + 2 * D - Real.log (room N) - Real.log ε)
    (hΛ0 : 0 ≤ Λ) (σ : I → Spin N) :
    q * q * 4 ^ j * tableGain u v J s (radii P k σ) +
        ∑ l ∈ Finset.univ.erase k, (price u v J q A Λ r (fun e => 2 ^ j * s e) (radii P l σ) +
          A * ∑ i, radii P l σ i) + Fintype.card I * Real.log (1-ε) ≤
      Real.log (trial D ε (fun σ => Real.exp
        (rise u v J P (fun e => q * q * (2 ^ j * s e)) σ)) σ) := by
  let s' (e : E) := 2 ^ j * s e
  choose S hS using fun l => exists_price (u := u) (v := v) (J := J) q A Λ r s' (radii P l σ)
  let R : Finset I := (Finset.univ.erase k).biUnion S
  have hR : (R.card : ℝ) ≤ ∑ l ∈ Finset.univ.erase k, ((S l).card : ℝ) := by
    exact_mod_cast Finset.card_biUnion_le
  let F (σ : I → Spin N) := Real.exp (rise u v J P (fun e => q * q * s' e) σ)
  let G := q * q * 4 ^ j * tableGain u v J s (radii P k σ) + ∑ l ∈ Finset.univ.erase k,
    q * tableGain u v J (fun e => q * s' e) ((S l).piecewise (fun _ => r) (radii P l σ)) -
      (C₁ + Fintype.card L * C) * R.card
  have hG (y : I → Spin N) (hy : ∀ i ∈ R, 0 < safe (y i)) : Real.exp G ≤ F (splice R σ y) := by
    refine Real.exp_le_exp.mpr ?_
    rw [rise, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have g1 := gain_le_splice (q := q * q) hC₁ h0 h1 hc0 hcr hrN hst₁ P k
      (Finset.empty_subset R) σ y hy s'
    rw [Finset.piecewise_empty] at g1
    have g2 : q * q * (4 ^ j * tableGain u v J s (radii P k σ)) ≤
        q * q * tableGain u v J s' (radii P k σ) :=
      mul_le_mul_of_nonneg_left (tableGain_pow hJ s _ j) (mul_self_nonneg q)
    have g3 : ∑ l ∈ Finset.univ.erase k, q * tableGain u v J (fun e => q * s' e)
        ((S l).piecewise (fun _ => r) (radii P l σ)) ≤ ∑ l ∈ Finset.univ.erase k,
          (tableGain u v J (fun e => q * q * s' e) (radii P l (splice R σ y)) + C * R.card) := by
      refine Finset.sum_le_sum fun l hl => ?_
      have h := gain_le_splice hC h0 h1 hc0 hcr hrN hst P l
        (Finset.subset_biUnion_of_mem S hl) σ y hy fun e => q * s' e
      simpa only [mul_assoc] using h
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at g3
    have g4 : ((Finset.univ.erase k).card : ℝ) * (C * R.card) ≤
        Fintype.card L * (C * R.card) := by
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hC (Nat.cast_nonneg _))
      exact_mod_cast Finset.card_le_univ _
    simp only [G]
    linarith only [g1, g2, g3, g4]
  have hF : Continuous F := (continuous_rise hJ P _).rexp
  have ht := le_trial (D := D) hε.le hε1.le hF (fun σ => (Real.exp_pos _).le) R σ
    (Real.exp_pos G).le hG
  have hb : 0 < ε * Real.exp (-(2 * D)) * room N :=
    mul_pos (mul_pos hε (Real.exp_pos _)) (room_pos N)
  have hq : 0 < 1 - ε := sub_pos.mpr hε1
  have hl := Real.log_le_log (mul_pos (mul_pos (pow_pos hb _) (pow_pos hq _)) (Real.exp_pos G)) ht
  rw [Real.log_mul (mul_pos (pow_pos hb _) (pow_pos hq _)).ne' (Real.exp_pos _).ne',
    Real.log_mul (pow_pos hb _).ne' (pow_pos hq _).ne', Real.log_exp, Real.log_pow, Real.log_pow,
    Real.log_mul (mul_pos hε (Real.exp_pos _)).ne' (room_pos N).ne',
    Real.log_mul hε.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
  refine le_trans ?_ hl
  have hp : ∑ l ∈ Finset.univ.erase k, (price u v J q A Λ r s' (radii P l σ) +
      A * ∑ i, radii P l σ i) = ∑ l ∈ Finset.univ.erase k,
        q * tableGain u v J (fun e => q * s' e) ((S l).piecewise (fun _ => r) (radii P l σ)) -
          Λ * ∑ l ∈ Finset.univ.erase k, ((S l).card : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hS l]
    ring
  change _ + ∑ l ∈ Finset.univ.erase k, (price u v J q A Λ r s' (radii P l σ) +
    A * ∑ i, radii P l σ i) + _ ≤ _
  rw [hp]
  have h2 := mul_le_mul_of_nonneg_left hR hΛ0
  have h3 : (R.card : ℝ) * (Real.log ε + -(2 * D) + Real.log (room N)) =
      (C₁ + Fintype.card L * C) * R.card - Λ * R.card := by
    rw [hΛ]
    ring
  rw [h3]
  simp only [G]
  linarith only [h2]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange
end
