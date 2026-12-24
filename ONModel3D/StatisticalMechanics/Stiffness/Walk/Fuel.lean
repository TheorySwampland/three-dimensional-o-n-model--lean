module

public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Limit
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Offset
import ONModel3D.StatisticalMechanics.Stiffness.Cut.Input
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The source of a power of the potential. It has all moments and decays like a
stretched exponential away from the given source, so its total weight is at most
the number of the sites and the moments of the potential in boxes, divided by the
square of the scale, continuity/scalar-variance/potential.md (5) and (7). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open MeasureTheory Function Set Filter ProbabilityTheory
open Color hiding climb rise excess
open Mark (Axes)
open Local (profile Decays)
open Frozen (stretched summable_stretched)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Classical Topology ENNReal

variable {N : ℕ+} {β R : ℝ} {E : Axes N} {x y : Site} {η : SpinConfiguration N}
  {Q : Finset Site} {g : Site → ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem push_le_pull (β : ℝ) (hR : 0 < R) (E : Axes N) (Q : Finset Site) (g : Site → ℝ) (x : Site)
    (η : SpinConfiguration N) :
    R ^ 2 * push β R E Q g x η ≤ |pull β 0 (amplitude E.p η) Q g x| := by
  have hR2 : 0 < R ^ 2 := by positivity
  rw [← le_div_iff₀' hR2]
  refine max_le ?_ (div_nonneg (abs_nonneg _) hR2.le)
  refine div_le_div_of_nonneg_right ?_ hR2.le
  calc _ ≤ |amplitude E.q η x * pull β 0 (amplitude E.p η) Q g x| := le_abs_self _
    _ = amplitude E.q η x * |pull β 0 (amplitude E.p η) Q g x| := by
      rw [abs_mul, abs_of_nonneg (amplitude_nonneg' _ _ _)]
    _ ≤ _ := mul_le_of_le_one_left (abs_nonneg _) (amplitude_le_one E η x).2

/-- All moments of the source decay like a stretched exponential. -/
theorem exists_push_moment (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) (m : ℕ) :
    ∃ K c : ℝ, 0 ≤ K ∧ 0 < c ∧ ∀ (R : ℝ) (Q : Finset Site) (g : Site → ℝ) (x : Site) (r : ℝ),
      0 < R → (∀ y, g y ∈ Icc (0:ℝ) 1) → 0 ≤ r → (∀ y ∈ Q, r ≤ dist x y) →
        ∫⁻ η, ENNReal.ofReal ((R ^ 2 * push β R E Q g x η) ^ (m + 1)) ∂(shade E ν).toMeasure ≤
          ENNReal.ofReal (K * profile c r) := by
  obtain ⟨e, hs, -, -⟩ := Cut.selected hβ hν ha
  obtain ⟨c, -, hd⟩ := Local.exists_decays N hβ ha.positive 0
  have hdec : Decays β 0 E ν 18 c :=
    hd ν e 0 0 E hs le_rfl le_rfl ha.equal.le (zero_mul _) (zero_mul _)
  obtain ⟨K, c', hK, hc', h⟩ := pull_moment hdec hβ.le le_rfl m
  refine ⟨K, c', hK, hc', fun R Q g x r hR hg hr hQ => ?_⟩
  have hg1 : ∀ y ∈ Q, |g y| ≤ 1 := fun y _ => abs_le.mpr ⟨by linarith [(hg y).1], (hg y).2⟩
  have hm : Measurable fun η : SpinConfiguration N =>
      ENNReal.ofReal (|pull β 0 (amplitude E.p η) Q g x| ^ (m + 1)) :=
    ((measurable_pull hβ.le 0 (Local.axisP E) Q g x).abs.pow_const _).ennreal_ofReal
  refine (lintegral_mono fun η => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg
    (sq_nonneg R) (push_nonneg β R E Q g x η)) (push_le_pull β hR E Q g x η) (m + 1))).trans ?_
  rw [shade, ProbabilityMeasure.toMeasure_map, lintegral_map hm (continuous_cover E).measurable]
  simp only [amplitude_p_cover]
  have hint : Integrable (fun σ => |pull β 0 (amplitude E.p σ) Q g x| ^ (m + 1)) ν.toMeasure :=
    integrable_pull_pow hβ.le le_rfl (Local.axisP E) hg1 x (m + 1)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun σ => pow_nonneg (abs_nonneg _) _)]
  exact ENNReal.ofReal_le_ofReal (h Q g x r hg1 hr hQ)

/-- A product of a source and a power is paid by a higher power and by a high
power of the source. -/
theorem mul_rpow_le_split {u s w : ℝ} {a : ℕ} (ha : 1 ≤ a) (hu : 0 ≤ u) (hs : 0 ≤ s) (hw : 0 < w) :
    s * u ^ ((a:ℝ) - 1/2) ≤ w * u ^ a + w⁻¹ ^ (2 * a - 1) * s ^ (2 * a) := by
  have hq : u ^ ((a:ℝ) - 1/2) = Real.sqrt u ^ (2 * a - 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hu]
    push_cast [Nat.cast_sub (show 1 ≤ 2 * a by omega)]
    ring_nf
  have hua : u ^ a = Real.sqrt u ^ (2 * a) := by rw [pow_mul, Real.sq_sqrt hu]
  have hr := Real.sqrt_nonneg u
  have he : 2 * a = 2 * a - 1 + 1 := by omega
  rw [hq, hua]
  rcases le_total s (w * Real.sqrt u) with h | h
  · refine le_trans (mul_le_mul_of_nonneg_right h (by positivity)) (le_trans (le_of_eq ?_)
      (le_add_of_nonneg_right (by positivity)))
    conv_rhs => rw [he, pow_succ]
    ring
  · have h1 : Real.sqrt u ≤ w⁻¹ * s := by rwa [inv_mul_eq_div, le_div_iff₀' hw]
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr h1 _) hs) (le_trans (le_of_eq ?_)
      (le_add_of_nonneg_left (by positivity)))
    conv_rhs => rw [he, pow_succ]
    rw [mul_pow]
    simp only [Nat.add_sub_cancel]
    ring

/-- The moment of the potential at one site, with the speed as weight. -/
def weighed (β R : ℝ) (E : Axes N) (ν : ProbabilityMeasure (SpinConfiguration N)) (Q : Finset Site)
    (g : Site → ℝ) (a : ℕ) (x : Site) : ℝ≥0∞ :=
  ∫⁻ η, ENNReal.ofReal (speed β E x η) * ENNReal.ofReal (pot β R E Q g x η ^ a)
    ∂(shade E ν).toMeasure

/-- The largest total moment in a translation of the box of radius n. -/
def heap (β R : ℝ) (E : Axes N) (ν : ProbabilityMeasure (SpinConfiguration N)) (Q : Finset Site)
    (g : Site → ℝ) (a n : ℕ) : ℝ≥0∞ := ⨆ z, ∑ x ∈ move z (box n), weighed β R E ν Q g a x

/-- The total weight of the source of a power of the potential. -/
theorem exists_fuel_le (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) {a : ℕ} (ha1 : 1 ≤ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ) (Q : Finset Site) (g : Site → ℝ) (n : ℕ), 0 < R →
      (∀ y, g y ∈ Icc (0:ℝ) 1) → Q ⊆ box n → fuel β R E ν Q g ((a:ℝ) + 1/2) ≤
        ENNReal.ofReal (C / R ^ 2) * (heap β R E ν Q g a n + (box n).card) := by
  obtain ⟨K, c, hK, hc, hmom⟩ := exists_push_moment (E := E) hβ hν ha (2 * a - 1)
  have he : 2 * a - 1 + 1 = 2 * a := by omega
  rw [he] at hmom
  let j : ℝ := ((2 * a - 1 : ℕ) : ℝ)
  have hj : 0 < j := by
    have h0 : 0 < 2 * a - 1 := by omega
    exact Nat.cast_pos.mpr h0
  let c₁ := c / 2 / j
  have hc₁ : 0 < c₁ := div_pos (half_pos hc) hj
  have hs₁ := summable_stretched hc₁
  have hs₂ := summable_stretched (half_pos hc)
  let p : ℝ := (a:ℝ) + 1/2
  have hp : 0 < p := by positivity
  let A := ∑' k, stretched c₁ k
  let B := ∑' k, stretched (c / 2) k
  have hpos (c : ℝ) (k : Site) : 0 < stretched c k := Real.exp_pos _
  have hA : 0 ≤ A := tsum_nonneg fun k => (hpos _ k).le
  have hB : 0 ≤ B := tsum_nonneg fun k => (hpos _ k).le
  refine ⟨p * (A + K * B), by positivity, fun R Q g n hR hg hQ => ?_⟩
  have hR2 : 0 < R ^ 2 := by positivity
  have hum := measurable_pot hβ.le R E Q g
  have hpm := measurable_push hβ.le R E Q g
  have hu0 := pot_nonneg (Q := Q) hβ.le (fun y => (hg y).1) R E
  have hs0 := push_nonneg β R E Q g
  have hsite (k x : Site) (hx : offset n x = k) :
      ∫⁻ η, ENNReal.ofReal (p * (speed β E x η * push β R E Q g x η *
        pot β R E Q g x η ^ (p - 1))) ∂(shade E ν).toMeasure ≤ ENNReal.ofReal (p / R ^ 2) *
          (ENNReal.ofReal (stretched c₁ k) * weighed β R E ν Q g a x +
            ENNReal.ofReal (K * stretched (c / 2) k)) := by
    let w := stretched c₁ k
    have hw : 0 < w := hpos _ _
    have h1 (η : SpinConfiguration N) : p * (speed β E x η * push β R E Q g x η *
        pot β R E Q g x η ^ (p - 1)) ≤ p / R ^ 2 * (w * (speed β E x η * pot β R E Q g x η ^ a) +
          w⁻¹ ^ (2 * a - 1) * (R ^ 2 * push β R E Q g x η) ^ (2 * a)) := by
      have h2 := mul_rpow_le_split ha1 (hu0 x η) (mul_nonneg hR2.le (hs0 x η)) hw
      have h3 : p - 1 = (a:ℝ) - 1/2 := by simp only [p]; ring
      have hv := speed_nonneg hβ.le E x η
      have hv1 := speed_le_one β E x η hβ.le
      have h4 : 0 ≤ w⁻¹ ^ (2 * a - 1) * (R ^ 2 * push β R E Q g x η) ^ (2 * a) :=
        mul_nonneg (by positivity) (pow_nonneg (mul_nonneg hR2.le (hs0 x η)) _)
      have h5 := mul_le_mul_of_nonneg_left h2 hv
      have h6 : p * (speed β E x η * push β R E Q g x η * pot β R E Q g x η ^ (p - 1)) =
          p / R ^ 2 * (speed β E x η * (R ^ 2 * push β R E Q g x η *
            pot β R E Q g x η ^ ((a:ℝ) - 1/2))) := by
        rw [h3]
        field_simp
      rw [h6]
      refine mul_le_mul_of_nonneg_left (h5.trans ?_) (by positivity)
      rw [mul_add]
      refine add_le_add (le_of_eq (by ring)) (mul_le_of_le_one_left h4 hv1)
    have hm : Measurable fun η => ENNReal.ofReal (w * (speed β E x η * pot β R E Q g x η ^ a)) :=
      (((measurable_speed hβ.le E x).mul ((hum x).pow_const a)).const_mul w).ennreal_ofReal
    have hq0 (η : SpinConfiguration N) : 0 ≤ (R ^ 2 * push β R E Q g x η) ^ (2 * a) :=
      pow_nonneg (mul_nonneg hR2.le (hs0 x η)) _
    have hv0 (η : SpinConfiguration N) : 0 ≤ speed β E x η * pot β R E Q g x η ^ a :=
      mul_nonneg (speed_nonneg hβ.le E x η) (pow_nonneg (hu0 x η) a)
    have hwi : 0 ≤ w⁻¹ ^ (2 * a - 1) := by positivity
    refine (lintegral_mono fun η => ENNReal.ofReal_le_ofReal (h1 η)).trans ?_
    have h7 (η : SpinConfiguration N) : ENNReal.ofReal (p / R ^ 2 * (w * (speed β E x η *
        pot β R E Q g x η ^ a) + w⁻¹ ^ (2 * a - 1) * (R ^ 2 * push β R E Q g x η) ^ (2 * a))) =
          ENNReal.ofReal (p / R ^ 2) * (ENNReal.ofReal (w * (speed β E x η *
            pot β R E Q g x η ^ a)) + ENNReal.ofReal (w⁻¹ ^ (2 * a - 1)) *
              ENNReal.ofReal ((R ^ 2 * push β R E Q g x η) ^ (2 * a))) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (mul_nonneg hw.le (hv0 η))
        (mul_nonneg hwi (hq0 η)), ENNReal.ofReal_mul hwi]
    simp only [h7]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul_right (add_le_add (le_of_eq ?_) ?_) _
    · rw [weighed, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun η => ?_
      rw [ENNReal.ofReal_mul hw.le, ENNReal.ofReal_mul (speed_nonneg hβ.le E x η)]
    · have h8 := hmom R Q g x ‖k‖ hR hg (norm_nonneg k)
        fun y hy => hx ▸ norm_offset_le (hQ hy)
      refine (mul_le_mul_right h8 _).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul hwi]
      refine congrArg ENNReal.ofReal ?_
      have h9 : w⁻¹ ^ (2 * a - 1) * profile c ‖k‖ = stretched (c / 2) k := by
        simp only [w, stretched, profile]
        rw [← Real.exp_neg, ← Real.exp_natCast_mul, ← Real.exp_add]
        refine congrArg Real.exp ?_
        change j * _ + _ = _
        simp only [c₁]
        field_simp
        ring
      rw [← h9]
      ring
  have hk (k : Site) : ∑ x ∈ move k (box n), (if offset n x = k then
      ∫⁻ η, ENNReal.ofReal (p * (speed β E x η * push β R E Q g x η *
        pot β R E Q g x η ^ (p - 1))) ∂(shade E ν).toMeasure else 0) ≤
        ENNReal.ofReal (p / R ^ 2) * (ENNReal.ofReal (stretched c₁ k) * heap β R E ν Q g a n +
          (box n).card * ENNReal.ofReal (K * stretched (c / 2) k)) := by
    refine (Finset.sum_le_sum fun x _ => (?_ : _ ≤ ENNReal.ofReal (p / R ^ 2) *
      (ENNReal.ofReal (stretched c₁ k) * weighed β R E ν Q g a x +
        ENNReal.ofReal (K * stretched (c / 2) k)))).trans ?_
    · split_ifs with hx
      · exact hsite k x hx
      · exact zero_le
    · rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
        show (move k (box n)).card = (box n).card from Finset.card_map _]
      exact mul_le_mul_right (add_le_add (mul_le_mul_right (le_iSup (fun z =>
        ∑ x ∈ move z (box n), weighed β R E ν Q g a x) k) _) le_rfl) _
  rw [fuel]
  refine (tsum_le_offset n _).trans ((tsum_le_tsum fun k => hk k).trans ?_)
  rw [ENNReal.tsum_mul_left, tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left,
    ← ENNReal.ofReal_tsum_of_nonneg (fun k => (hpos _ k).le) hs₁,
    ← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg hK (hpos _ k).le) (hs₂.mul_left K),
    tsum_mul_left]
  have h1 : ENNReal.ofReal A ≤ ENNReal.ofReal (A + K * B) :=
    ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (mul_nonneg hK hB))
  have h2 : ENNReal.ofReal (K * B) ≤ ENNReal.ofReal (A + K * B) :=
    ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left hA)
  calc _ ≤ ENNReal.ofReal (p / R ^ 2) * (ENNReal.ofReal (A + K * B) * heap β R E ν Q g a n +
        (box n).card * ENNReal.ofReal (A + K * B)) := mul_le_mul_right
          (add_le_add (mul_le_mul_left h1 _) (mul_le_mul_right h2 _)) _
    _ = ENNReal.ofReal (p / R ^ 2) * ENNReal.ofReal (A + K * B) *
        (heap β R E ν Q g a n + (box n).card) := by ring
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact congrArg (fun q => ENNReal.ofReal q * _) (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
