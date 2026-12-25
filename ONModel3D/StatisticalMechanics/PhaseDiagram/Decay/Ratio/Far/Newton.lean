module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Far.Cutoff
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Green
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Mass

/-! The Laplace window reads the total mass of a Newton kernel seen from any
point near the origin, summable/loss.md (3). The kernel is the smoothed one, so
that the constant is a convergent lattice sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Far

open Filter
open Radial (cutoff square rad lap newton mass current face)
open scoped Topology

theorem lap_shift (f : Site → ℝ) (x y : Site) : lap (fun y => f (y - x)) y = lap f (y - x) := by
  simp only [lap, add_sub_right_comm, sub_right_comm]

theorem half_nonneg (j : ℕ) (x : Site) : 0 ≤ half j x :=
  div_nonneg (Radial.cutoff_nonneg _ x) (by norm_num)

theorem half_le (j : ℕ) (x : Site) : half j x ≤ 1 / 2 := by
  rw [half]
  linarith [Radial.cutoff_le_one (2 ^ j) x]

theorem half_one {j : ℕ} {x : Site} (hx : 2 * rad x ≤ 2 ^ j) : half j x = 1 / 2 := by
  have h1 : 2 * (rad x : ℝ) ≤ 2 ^ j := by exact_mod_cast hx
  rw [half, Radial.cutoff_one (by positivity)]
  nlinarith [Radial.square_le x, Nat.cast_nonneg (α := ℝ) (rad x)]

/-- Summation by parts for the compactly supported cutoff. -/
theorem parts (j : ℕ) (g : Site → ℝ) :
    ∑ y ∈ box (2 ^ (j + 2)), lap (half j) y * g y = ∑ y ∈ box (2 ^ (j + 2)), half j y * lap g y := by
  have h := Radial.green_box (half j) g (2 ^ (j + 2))
  have hp : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by ring
  have hp1 := Nat.one_le_two_pow (n := j + 1)
  have hz : ∑ k, ∑ x ∈ face k (2 ^ (j + 2)), |current (half j) g k x| = 0 := by
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun x hx => ?_
    have h1 : 2 ^ (j + 2) ≤ rad x := by
      have := Radial.natAbs_le_rad x k
      rcases (Finset.mem_filter.mp hx).2 with h | h
      · have h' : (x k).natAbs = 2 ^ (j + 2) := by rw [h]; exact Int.natAbs_natCast _
        omega
      · have h' : (x k).natAbs = 2 ^ (j + 2) + 1 := by rw [h, Int.natAbs_neg]; exact Int.natAbs_natCast (2 ^ (j + 2) + 1)
        omega
    have h2 := Radial.rad_le_add_step x k
    rw [current, half_far (by omega), half_far (by omega)]
    simp
  rw [hz] at h
  have := abs_nonpos_iff.mp h
  rw [Finset.sum_sub_distrib] at this
  exact sub_eq_zero.mp this

/-- The Laplace window against the smoothed Newton kernel, uniformly in the centre. -/
theorem newton_limit {ε : ℝ} (hε : 0 < ε) : ∀ᶠ b : ℕ in atTop, ∀ x ∈ box (2 ^ b / 1000),
    |∑ y ∈ box (2 ^ (b + 2)), wave b y * newton (y - x) - mass / 2| ≤ ε := by
  have hs := Radial.summable_lap_newton
  have ht : Tendsto (fun b : ℕ => ∑ z ∈ box (2 ^ b / 4), lap newton z) atTop (𝓝 mass) := by
    refine hs.hasSum.comp (Radial.tendsto_box.comp ?_)
    refine tendsto_atTop.mpr fun M => ?_
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1:ℕ) < 2)).eventually_ge_atTop
      (4 * M)] with b hb
    omega
  filter_upwards [ht.eventually (lt_mem_nhds (by linarith : mass - ε < mass))] with b hb x hx
  have hx := Radial.mem_box_iff.mp hx
  have h1 : ∑ y ∈ box (2 ^ (b + 2)), wave b y * newton (y - x) =
      ∑ y ∈ box (2 ^ (b + 2)), half b y * lap newton (y - x) := by
    simp only [wave_apply, ← lap_shift]
    exact parts b fun y => newton (y - x)
  have h2 : ∑ y ∈ box (2 ^ (b + 2)), half b y * lap newton (y - x) =
      ∑' z, half b (z + x) * lap newton z := by
    have he : ∑' y, half b y * lap newton (y - x) =
        ∑ y ∈ box (2 ^ (b + 2)), half b y * lap newton (y - x) := tsum_eq_sum fun y hy => by
      rw [Radial.mem_box_iff] at hy
      rw [half_far, zero_mul]
      have : 2 ^ (b + 2) = 2 * 2 ^ (b + 1) := by ring
      omega
    rw [← he, ← (Equiv.addRight x).tsum_eq]
    exact tsum_congr fun z => by simp
  have hL := Radial.lap_newton_nonneg
  have hs1 : Summable fun z => half b (z + x) * lap newton z :=
    .of_nonneg_of_le (fun z => mul_nonneg (half_nonneg _ _) (hL z))
      (fun z => mul_le_mul_of_nonneg_right (half_le _ _) (hL z)) (hs.mul_left (1 / 2))
  have hup : ∑' z, half b (z + x) * lap newton z ≤ mass / 2 := by
    refine (hs1.tsum_le_tsum (fun z => mul_le_mul_of_nonneg_right (half_le _ _) (hL z))
      (hs.mul_left (1 / 2))).trans_eq ?_
    rw [tsum_mul_left, mass]
    ring
  have hlow : (∑ z ∈ box (2 ^ b / 4), lap newton z) / 2 ≤ ∑' z, half b (z + x) * lap newton z := by
    refine le_trans (le_of_eq ?_) (hs1.sum_le_tsum (box (2 ^ b / 4))
      fun z _ => mul_nonneg (half_nonneg _ _) (hL z))
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [Radial.mem_box_iff] at hz
    have := Radial.rad_add_le z x
    rw [half_one (by omega)]
    ring
  rw [h1, h2, abs_le]
  constructor <;> linarith

/-- The absolute mass of the Laplace window. -/
theorem wave_mass : ∃ K : ℝ, 0 < K ∧ ∀ b : ℕ, ∑ y ∈ box (2 ^ (b + 2)), |wave b y| ≤ K * 2 ^ b := by
  obtain ⟨K, hK, h⟩ := wave_bound
  refine ⟨729 * K + 1, by positivity, fun b => ?_⟩
  refine (Finset.sum_le_card_nsmul _ _ _ fun y _ => h b y).trans ?_
  rw [nsmul_eq_mul, Radial.card_box]
  have h1 : (1:ℝ) ≤ 2 ^ b := one_le_pow₀ (by norm_num)
  have h2 : 2 * ((2 ^ (b + 2) : ℕ) : ℝ) + 1 ≤ 9 * 2 ^ b := by
    push_cast
    rw [pow_add]
    linarith
  calc _ ≤ (9 * 2 ^ b : ℝ) ^ 3 * (K / 4 ^ b) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2 3) (by positivity)
    _ = 729 * K * 2 ^ b := by
        rw [show (4:ℝ) ^ b = 2 ^ b * 2 ^ b by rw [← mul_pow]; norm_num]
        field_simp
        ring
    _ ≤ _ := by nlinarith

/-- The distances met by the window from a centre near the origin. -/
theorem wave_range {b : ℕ} (hb : 4 ≤ b) {x y : Site} (hx : x ∈ box (2 ^ b / 1000))
    (hy : wave b y ≠ 0) : 2 ^ b ≤ 4 * rad (y - x) ∧ rad (y - x) ≤ 4 * 2 ^ b := by
  have hx := Radial.mem_box_iff.mp hx
  rw [wave_apply] at hy
  have h1 : 2 ^ b < 2 * (rad y + 1) := not_le.mp fun h => hy (lap_half_near h)
  have h2 : rad y < 2 ^ (b + 1) + 1 := not_le.mp fun h => hy (lap_half_far h)
  have h3 : 2 ^ (b + 1) = 2 * 2 ^ b := by ring
  have h4 : 2 ^ 4 ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
  have h5 := Radial.rad_add_le (y - x) x
  have h6 := Radial.rad_add_le y (-x)
  rw [sub_add_cancel] at h5
  rw [← sub_eq_add_neg, Radial.rad_neg] at h6
  omega

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Far
end
