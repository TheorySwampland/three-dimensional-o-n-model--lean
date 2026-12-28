module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Gauge.Volume

/-! Finite shell iteration on one marked realization. A link on
each annulus is bounded at its inner radius. The scale inequality
for the quadratic envelope sums the shells with uniform cost. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked

open Critical Filter NonGaussian StatisticalMechanics.PhaseDiagram
open Collision.Ring (spinUnit link reach cube cube_card_box cube_card_upper mem_box_reach_iff)
open Harmonic.Spatial (point unit unit_pos unit_zero)
open IntegerCharge.Growth.Price (Shape envelope)
open Reheat (profile)
open Return (rowUnit lattice_edge)
open scoped Topology

variable {α B r : ℝ} {b : ℕ → Band} {u : ℕ → ℕ} {P : FieldLaw 2}

private theorem shell (hu : Tendsto u atTop atTop)
    (hl : HasFieldLimit atTop (fun i => row (b i) (u i)) P)
    (hs : Shape (profile P)) (hr : 0 < r) :
    ∀ᶠ i in atTop, volume (b i) (u i) r ≤ volume (b i) (u i) (r/2) +
      216 * r^3 * envelope (profile P) (r/2) := by
  filter_upwards [hu.eventually (cube_card_upper hr), lattice_edge hu hl hs (half_pos hr)]
    with i hcard hedge
  let n := u i
  let D := box (reach n r) \ box (reach n (r/2))
  have hz := unit_pos n
  have ha : reach n (r/2) ≤ reach n r :=
    Nat.floor_mono (div_le_div_of_nonneg_right (half_le_self hr.le) hz.le)
  have hd : unit n^3 * D.card ≤ 27*r^3 := by
    refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card
      (show D ⊆ box (reach n r) from Finset.sdiff_subset))) (pow_pos hz _).le).trans ?_
    rw [← cube_card_box n 0 r]
    exact hcard _
  have he (x : Site) (hx : x ∈ D) :
      spinUnit (rowUnit (b i)) n^2 * twoPoint (XY.freeState (b i)) x ≤
        8 * envelope (profile P) (r/2) := by
    have ht : r/2 ≤ dist (point n x) (point n 0) := by
      by_contra! h
      have hy := (mem_box_reach_iff (half_pos hr).le n x 0).mpr h.le
      rw [sub_zero] at hy
      exact (Finset.mem_sdiff.mp hx).2 hy
    simpa only [link,sub_zero] using hedge x 0 ht
  have ht := Finset.sum_le_card_nsmul D _ _ he
  rw [nsmul_eq_mul,← Finset.mul_sum] at ht
  have hp := hs.envelope_pos (half_pos hr)
  have hb := mul_le_mul_of_nonneg_left ht (pow_pos hz 3).le
  rw [← mul_assoc, ← mul_assoc] at hb
  unfold volume boxSum
  rw [← Finset.sum_sdiff (Cut.box_subset ha),mul_add,add_comm _ (unit _ ^ 3 * _ * _)]
  exact add_le_add le_rfl (hb.trans ((mul_le_mul_of_nonneg_right hd
    (by positivity)).trans_eq (by ring)))

private theorem excess (hu : Tendsto u atTop atTop)
    (hl : HasFieldLimit atTop (fun i => row (b i) (u i)) P)
    (hs : Shape (profile P)) (hr : 0 < r) :
    ∀ᶠ i in atTop, volume (b i) (u i) r - 1728*r^3*envelope (profile P) r ≤
      volume (b i) (u i) (r/2) - 1728*(r/2)^3*envelope (profile P) (r/2) := by
  have ht := mul_le_mul_of_nonneg_left (hs.scale (half_pos hr) (half_le_self hr.le)) hr.le
  filter_upwards [shell hu hl hs hr] with i hi
  linarith only [ht,hi]

theorem box_bound (hu : Tendsto u atTop atTop)
    (hl : HasFieldLimit atTop (fun i => row (b i) (u i)) P)
    (hα : 0 < α) (hB : 0 < B)
    (hh : ∀ᶠ i in atTop, Charge.Regular (X (b i)) (1+α) B (2^(u i)))
    (hs : Shape (profile P)) (hr : 0 < r) :
    ∀ᶠ i in atTop, volume (b i) (u i) r ≤ 1729*r^3*envelope (profile P) r := by
  let t (k : ℕ) := r / 2^k
  have ht (k : ℕ) : 0 < t k := by unfold t; positivity
  have hz : Tendsto t atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  have hb (k : ℕ) : ∀ᶠ i in atTop,
      volume (b i) (u i) r - 1728*r^3*envelope (profile P) r ≤
        volume (b i) (u i) (t k) - 1728*(t k)^3*envelope (profile P) (t k) := by
    induction k with
    | zero => simp [t]
    | succ k ih =>
      rw [show t (k+1) = t k / 2 by unfold t; rw [pow_succ,div_div]]
      filter_upwards [ih,excess hu hl hs (ht k)] with i hi hi' using hi.trans hi'
  have hp := hs.envelope_pos hr
  obtain ⟨k,hk,hk'⟩ := ((hz.eventually_le_const zero_lt_one).and
    (hz.eventually_le_const (show 0 < r^3*envelope (profile P) r / B by positivity))).exists
  have hk'' := (le_div_iff₀' hB).mp hk'
  filter_upwards [hb k,remnant hu hα hB hh (ht k) hk] with i hi hi'
  have hu' := (hi.trans (sub_le_self _ (mul_nonneg (mul_nonneg (by norm_num)
    (pow_pos (ht k) 3).le) (hs.envelope_pos (ht k)).le))).trans (hi'.trans hk'')
  linarith only [hu']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked
