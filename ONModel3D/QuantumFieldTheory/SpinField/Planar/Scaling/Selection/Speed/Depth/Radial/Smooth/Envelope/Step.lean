module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Tail
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Lift a summable discrete majorant to a real-time envelope. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Smooth

open Filter MeasureTheory Set
open scoped Topology

private theorem floor_dist {x y R : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : |x - y| ≤ R) :
    (Nat.dist ⌊x⌋₊ ⌊y⌋₊ : ℝ) ≤ R + 1 := by
  obtain ⟨hl, hh⟩ := abs_le.mp h
  rcases le_total ⌊x⌋₊ ⌊y⌋₊ with hxy | hyx
  · rw [Nat.dist_eq_sub_of_le hxy, Nat.cast_sub hxy]
    linarith only [Nat.floor_le hy, Nat.lt_floor_add_one x, hl]
  rw [Nat.dist_eq_sub_of_le_right hyx, Nat.cast_sub hyx]
  linarith only [Nat.floor_le hx, Nat.lt_floor_add_one y, hh]

private theorem scale_sqrt {x y K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (h : x ≤ L ^ 2 * y) :
    K * Real.sqrt x ≤ L * (K * Real.sqrt y) := by
  have hs := Real.sqrt_le_sqrt h
  rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL] at hs
  exact (mul_le_mul_of_nonneg_left hs hK).trans_eq (mul_left_comm _ _ _)

private theorem time_dist (s₀ : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (n i : ℕ) :
    |time s₀ ℓ n - time s₀ ℓ i| = ℓ * (Nat.dist n i : ℝ) := by
  rw [show time s₀ ℓ n - time s₀ ℓ i = ℓ * ((n : ℝ) - i) by unfold time; ring,
    abs_mul, abs_of_pos hℓ]
  congr 1
  rcases le_total n i with hni | hin
  · rw [Nat.dist_eq_sub_of_le hni, Nat.cast_sub hni, abs_sub_comm, abs_of_nonneg]
    exact sub_nonneg.mpr (Nat.cast_le.mpr hni)
  rw [Nat.dist_eq_sub_of_le_right hin, Nat.cast_sub hin, abs_of_nonneg]
  exact sub_nonneg.mpr (Nat.cast_le.mpr hin)

/-- A summable majorant of the squared integer readings yields a real-time
envelope with comparison constant two on every fixed mesh block. -/
theorem envelope_of_sequence {H : ℝ → ℝ} (hH : Envelope H 1) (f : ℕ → ℝ)
    (hf : ∀ n : ℕ, H n ^ 2 ≤ f n) (hs : Summable f)
    (hpoly : ∀ n i, f n ≤ ((Nat.dist n i : ℝ) + 1) ^ 2 * f i)
    (hloc : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ i, Nat.dist n i ≤ k → f n ≤ 4 * f i) :
    ∃ G : ℝ → ℝ, (∀ᶠ t in atTop, H t ≤ G t) ∧
      (∀ ℓ > (0 : ℝ), Envelope G ℓ) ∧ ∀ s₀ : ℝ, ∀ ℓ > (0 : ℝ), Uniform atTop (G ∘ time s₀ ℓ) 2 := by
  obtain ⟨K, hK, hcompare⟩ := hH.compare
  have hK₀ := zero_le_one.trans hK
  have hnonneg (n : ℕ) : 0 ≤ f n := (sq_nonneg _).trans (hf n)
  let G (t : ℝ) := K * Real.sqrt (f ⌊t⌋₊)
  have hG (t : ℝ) : 0 ≤ G t := mul_nonneg hK₀ (Real.sqrt_nonneg _)
  have hgrowth {x y R : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : |x - y| ≤ R) :
      G x ≤ (R + 2) * G y := by
    have hr : 0 ≤ R := (abs_nonneg _).trans hxy
    have hd : (Nat.dist ⌊x⌋₊ ⌊y⌋₊ : ℝ) + 1 ≤ R + 2 := by
      linarith only [floor_dist hx hy hxy]
    refine scale_sqrt hK₀ (add_nonneg hr zero_le_two) ((hpoly ⌊x⌋₊ ⌊y⌋₊).trans ?_)
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) zero_le_one) hd 2) (hnonneg _)
  have hmeas : Measurable G :=
    measurable_const.mul ((measurable_of_countable f).comp Nat.measurable_floor).sqrt
  have hsquare : ∃ t₀, IntegrableOn (fun t => G t ^ 2) (Ioi t₀) := by
    refine integrable_of_window (s₀ := 0) (t₀ := 0) zero_lt_one (hmeas.pow_const 2).aemeasurable
      ((hs.mul_left (K ^ 2)).mul_left (3 ^ 2)) ?_
    refine .of_forall fun n t ht => ?_
    have hw : (n : ℝ) < t ∧ t ≤ (n : ℝ) + 1 := by simpa [time] using ht
    have hd : |t - (n : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith only [hw.1], sub_le_iff_le_add'.mpr hw.2⟩
    have hpow := pow_le_pow_left₀ (hG t) (hgrowth ((Nat.cast_nonneg n).trans hw.1.le) (Nat.cast_nonneg n) hd) 2
    have hnat : G (n : ℝ) ^ 2 = K ^ 2 * f n := by
      simp only [G, Nat.floor_natCast, mul_pow, Real.sq_sqrt (hnonneg n)]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simpa only [show (1 : ℝ) + 2 = 3 by norm_num, mul_pow, hnat] using hpow
  refine ⟨G, ?_, ?_, ?_⟩
  · have ht : Tendsto (fun x : ℝ => (⌊x⌋₊ : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop
    filter_upwards [ht.eventually hcompare, eventually_ge_atTop (0 : ℝ)] with t ht hn
    refine (ht t ⟨Nat.floor_le hn, (Nat.lt_floor_add_one t).le⟩).2.trans ?_
    exact mul_le_mul_of_nonneg_left
      ((Real.sqrt_sq (hH.nonneg _)).symm.trans_le (Real.sqrt_le_sqrt (hf _))) hK₀
  · intro ℓ hℓ
    refine ⟨hG, hsquare, ℓ + 2, by linarith only [hℓ], ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx y hy
    have hxy : |y - x| ≤ ℓ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hy.1)]
      linarith only [hy.2]
    have hy₀ := hx.trans hy.1
    exact ⟨hgrowth hx hy₀ ((abs_sub_comm _ _).trans_le hxy), hgrowth hy₀ hx hxy⟩
  intro s₀ ℓ hℓ k
  let j : ℕ := ⌈ℓ * (k : ℝ) + 1⌉₊
  have ht := tendsto_time s₀ hℓ
  have hflo : Tendsto (fun n => ⌊time s₀ ℓ n⌋₊) atTop atTop := tendsto_nat_floor_atTop.comp ht
  filter_upwards [ht.eventually_ge_atTop (ℓ * (k : ℝ)), hflo.eventually (hloc j)] with n hn hn' i hi
  have hclose : |time s₀ ℓ n - time s₀ ℓ i| ≤ ℓ * (k : ℝ) :=
    (time_dist s₀ hℓ n i).trans_le (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) hℓ.le)
  have hn₀ := (mul_nonneg hℓ.le (Nat.cast_nonneg k)).trans hn
  have hi₀ : 0 ≤ time s₀ ℓ i := by linarith only [hn, (abs_le.mp hclose).2]
  have hd : Nat.dist ⌊time s₀ ℓ n⌋₊ ⌊time s₀ ℓ i⌋₊ ≤ j :=
    Nat.cast_le.mp ((floor_dist hn₀ hi₀ hclose).trans (Nat.le_ceil _))
  apply scale_sqrt hK₀ two_pos.le
  simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using hn' _ hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Smooth
end
