module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Average.Decay
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! The logarithmic average of a lattice kernel along a ray over one dyadic
scale, summable/laplacian.md. Roundings of the ray at bounded distance and
neighbouring rays have nearly the same average. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open MeasureTheory QFTInfra.Foundation
open Radial (rad exists_rad abs_le_rad)

/-- The weighted values along a lattice path over one dyadic scale. -/
def layer (D : Site → ℝ) (q : ℝ → Site) (i : ℕ) : ℝ :=
  ∫ t in (2:ℝ)^i..2^(i+1), t^4 * D (q t)

/-- A lattice path at bounded distance from a ray. -/
structure Near (K : ℝ) (x : Point 2) (q : ℝ → Site) : Prop where
  measurable : Measurable q
  close : ∀ t : ℝ, 0 < t → ∀ k, |(q t k : ℝ) - t * x k| ≤ K

variable {D : Site → ℝ} {a K : ℝ}

theorem rad_sub_le {t δ : ℝ} {x y : Point 2} {p q : Site} (ht : 0 ≤ t)
    (hxy : ∀ k, |x k - y k| ≤ δ) (hp : ∀ k, |(p k : ℝ) - t * x k| ≤ K)
    (hq : ∀ k, |(q k : ℝ) - t * y k| ≤ K) : (rad (q-p) : ℝ) ≤ 2*K + t*δ := by
  obtain ⟨k,hk⟩ := exists_rad (q-p)
  have h1 : (rad (q-p) : ℝ) = |(q k : ℝ) - p k| := by
    rw [← hk, Nat.cast_natAbs, Pi.sub_apply]; push_cast; rfl
  rw [h1, abs_le]
  have h2 := abs_le.1 (hp k)
  have h3 := abs_le.1 (hq k)
  have h4 := abs_le.1 (hxy k)
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h4.1 ht, mul_le_mul_of_nonneg_left h4.2 ht]

theorem radius_lower (ha : 0 < a) (hK : 0 ≤ K) : ∃ l : ℕ, ∀ (i : ℕ) (t δ : ℝ) (x y : Point 2)
    (p q : Site), (2:ℝ)^i ≤ t → δ ≤ a/4 → (∃ k, a ≤ |x k|) → (∀ k, |x k - y k| ≤ δ) →
    (∀ k, |(p k : ℝ) - t * x k| ≤ K) → (∀ k, |(q k : ℝ) - t * y k| ≤ K) →
    l + 6 ≤ i → 2^i + 2^l * rad (q-p) ≤ 2^l * rad p := by
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt ((4 + 12*K)/a) one_lt_two
  rw [div_lt_iff₀ ha] at hl
  refine ⟨l, fun i t δ x y p q ht hδ ⟨k,hk⟩ hxy hp hq hi => ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hlt : (2:ℝ)^l ≤ t := (pow_le_pow_right₀ (by norm_num) (by omega)).trans ht
  have h1 := rad_sub_le ht0.le hxy hp hq
  have h2 : a * t - K ≤ rad p := by
    have h3 := abs_le_rad p k
    have h4 := abs_sub_abs_le_abs_sub (t * x k) (p k : ℝ)
    rw [abs_mul, abs_of_pos ht0, abs_sub_comm] at h4
    nlinarith [hp k]
  have hP : (0:ℝ) < 2^l := by positivity
  have h5 := mul_le_mul_of_nonneg_left h1 hP.le
  have h6 := mul_le_mul_of_nonneg_left h2 hP.le
  have h7 : (2:ℝ)^l * (t*δ) ≤ 2^l * (t * (a/4)) := by gcongr
  have h8 := mul_le_mul_of_nonneg_right hl.le ht0.le
  have h9 := mul_le_mul_of_nonneg_right hlt hK
  have : (2:ℝ)^i + 2^l * rad (q-p) ≤ 2^l * rad p := by nlinarith
  exact_mod_cast this

theorem Decaying.integrable (h : Decaying D) {q : ℝ → Site} (hq : Measurable q) (u v : ℝ) :
    IntervalIntegrable (fun t => t^4 * D (q t)) volume u v := by
  obtain ⟨M,-,hM⟩ := h.global
  have hD : Measurable fun t => D (q t) := (measurable_of_countable D).comp hq
  exact intervalIntegrable_iff.2 (Integrable.mul_bdd (c := M)
    (intervalIntegrable_iff.1 ((continuous_pow 4).intervalIntegrable u v))
    hD.aestronglyMeasurable (Filter.Eventually.of_forall fun t => hM (q t)))

theorem layer_bound {f : ℝ → ℝ} {i : ℕ} {B : ℝ}
    (hf : ∀ t, (2:ℝ)^i ≤ t → t ≤ 2^(i+1) → 32^i * |f t| ≤ B) :
    |∫ t in (2:ℝ)^i..2^(i+1), t^4 * f t| ≤ 16 * B := by
  have hp : (0:ℝ) < 2^i := by positivity
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (2:ℝ)^i) (b := 2^(i+1))
    (f := fun t => t^4 * f t) (C := 16 * B / 2^i) fun t ht => ?_
  · rw [pow_succ, show (2:ℝ)^i * 2 - 2^i = 2^i by ring, abs_of_pos hp,
      div_mul_cancel₀ _ hp.ne'] at h
    exact h
  · rw [Set.uIoc_of_le (pow_le_pow_right₀ (by norm_num) (by omega))] at ht
    have h1 := hf t ht.1.le ht.2
    have ht0 : 0 < t := hp.trans ht.1
    have h2 : t^4 ≤ (2^i*2)^4 := by
      have := ht.2
      rw [pow_succ] at this
      gcongr
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < t^4 by positivity), le_div_iff₀ hp]
    calc t^4 * |f t| * 2^i ≤ (2^i*2)^4 * |f t| * 2^i := by gcongr
      _ = 16 * (32^i * |f t|) := by
        rw [show (32:ℝ)^i = (2^i)^5 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]; ring
      _ ≤ _ := by gcongr

theorem Decaying.layer_size (h : Decaying D) (ha : 0 < a) (hK : 0 ≤ K) :
    ∃ l C, 0 ≤ C ∧ ∀ i (x : Point 2) p, (∃ k, a ≤ |x k|) → Near K x p →
      |layer D p i| ≤ C * energy D (i-l) := by
  obtain ⟨l,hl⟩ := radius_lower ha hK
  obtain ⟨C,hC,hc⟩ := h.point l
  refine ⟨l, 16*C, by positivity, fun i x p hx hp => ?_⟩
  rw [mul_assoc]
  refine layer_bound fun t ht _ => hc i (p t) fun hi => ?_
  have h1 := hp.close t (lt_of_lt_of_le (by positivity) ht)
  exact (Nat.le_add_right _ _).trans
    (hl i t 0 x x (p t) (p t) ht (by positivity) hx (by simp) h1 h1 hi)

theorem Decaying.layer_close (h : Decaying D) (ha : 0 < a) (hK : 0 ≤ K) :
    ∃ l C, 0 ≤ C ∧ ∀ i δ (x y : Point 2) p q, 0 ≤ δ → δ ≤ a/4 → (∃ k, a ≤ |x k|) →
      (∀ k, |x k - y k| ≤ δ) → Near K x p → Near K y q →
      |layer D q i - layer D p i| ≤ C * (δ + (2^i)⁻¹) * energy D (i-l) := by
  obtain ⟨l,hl⟩ := radius_lower ha hK
  obtain ⟨C,hC,hc⟩ := h.pair l
  refine ⟨l, 16*(C*(2*K+2)), by positivity, fun i δ x y p q hδ hδa hx hxy hp hq => ?_⟩
  have hE := (h.regular.pos (i-l)).le
  unfold layer
  rw [← intervalIntegral.integral_sub (h.integrable hq.measurable _ _)
    (h.integrable hp.measurable _ _)]
  simp only [← mul_sub]
  rw [mul_assoc, mul_assoc]
  refine layer_bound fun t ht ht2 => ?_
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have h1 := hp.close t ht0
  have h2 := hq.close t ht0
  refine (hc i (p t) (q t) (hl i t δ x y _ _ ht hδa hx hxy h1 h2)).trans ?_
  have h3 := rad_sub_le ht0.le hxy h1 h2
  have h4 : (rad (q t - p t) : ℝ) / 2^i ≤ (2*K+2) * (δ + (2^i)⁻¹) := by
    rw [div_le_iff₀ (by positivity)]
    have h5 : t * δ ≤ 2^i * 2 * δ := by rw [← pow_succ]; gcongr
    have h6 : (2*K+2) * (δ + (2^i)⁻¹) * 2^i = (2*K+2) * δ * 2^i + (2*K+2) := by
      field_simp
    rw [h6]
    nlinarith [show 0 ≤ K * δ * 2^i by positivity]
  calc C * ((rad (q t - p t) : ℝ) / 2^i) * energy D (i-l)
      ≤ C * ((2*K+2) * (δ + (2^i)⁻¹)) * energy D (i-l) := by gcongr
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
