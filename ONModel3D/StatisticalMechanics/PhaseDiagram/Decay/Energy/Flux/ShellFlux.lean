module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Flux.ShellDrop

/-! The Laplace shell read by an even function is its transverse flux up to the
Laplacians of the outer shells, non-gaussianity/reconnect/prefix.md (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open Finset Filter
open Infrared (step)
open Radial (lap rad slice square cutoff cutoff_zero sq_rad_le mem_box_iff green_box)
open scoped Topology

theorem wave_sum (l : ℕ) (u : Site → ℝ) {M : ℕ} (hM : 2 ^ (l + 2) ≤ M) :
    (Ratio.wave l).sum (fun x c => c * u x) =
      ∑ x ∈ box M, lap (fun y => cutoff ((2 ^ l : ℕ) : ℝ) y / 2) x * u x := by
  classical
  have h1 : (Ratio.wave l).sum (fun x c => c * u x) =
      ∑ x ∈ box (2 ^ (l + 2)), lap (fun y => cutoff ((2 ^ l : ℕ) : ℝ) y / 2) x * u x := by
    rw [Ratio.wave, ← Finsupp.sum_finsetSum_index (by simp) (by intros; ring)]
    refine sum_congr rfl fun x _ => ?_
    rw [Finsupp.sum_single_index (zero_mul _)]
    push_cast
    rfl
  rw [h1]
  refine sum_subset (fun x hx => mem_box_iff.mpr ((mem_box_iff.mp hx).trans hM)) fun x _ hx => ?_
  rw [mem_box_iff, not_le, pow_add] at hx
  have hp : 0 < 2 ^ l := Nat.two_pow_pos l
  have hz (y : Site) (hy : 2 * 2 ^ l ≤ rad y) : cutoff ((2 ^ l : ℕ) : ℝ) y = 0 := by
    have h2 := sq_rad_le hy
    rw [Nat.cast_mul, mul_pow] at h2
    exact cutoff_zero (Nat.cast_pos.mpr hp) (le_trans (le_of_eq (by norm_num)) h2)
  rw [lap, sum_eq_zero, zero_mul]
  intro k _
  have h3 := Radial.rad_le_add_step x k
  have h4 := Radial.rad_le_sub_step x k
  rw [hz x (by omega), hz (x + step k) (by omega), hz (x - step k) (by omega)]
  simp

/-- The comparison on one large cube. -/
theorem shell_cube {u : Site → ℝ} {l : ℕ} {b : ℝ} {a : ℕ → ℝ} (hl : 1 ≤ l) (hb : 0 ≤ b)
    (hu : ∀ x, u (Ratio.turn x) = u x)
    (hd : ∀ x k, 2 ^ (l-1) ≤ rad x → |u (x + step k) - u x| ≤ b / (rad x : ℝ) ^ 2)
    (ha : ∀ h, 0 ≤ a h)
    (hL : ∀ h x, l - 1 ≤ h → x ∈ Radial.shell h → |lap u x| ≤ a h / 8 ^ h)
    (hs : Summable fun h => a h / 2 ^ h) {M : ℕ} (hM : 2 ^ (l + 2) ≤ M) :
    |(Ratio.wave l).sum (fun x c => c * u x) -
        (∑ y ∈ patch M, (u (slice (2 ^ l) y) - u (slice (2 ^ (l+1)) y))) / 2 ^ l| ≤
      125 / 2 * (∑' h, 2 ^ l * a (h + (l-1)) / 2 ^ (h + (l-1))) + 75 * (2 ^ l * b) / M := by
  have hR : 0 < 2 ^ l := Nat.two_pow_pos l
  have hl2 : 2 ^ l = 2 * 2 ^ (l-1) := by rw [← pow_succ']; congr 1; omega
  have hM2 : 2 * 2 ^ l < M := by
    rw [pow_add] at hM
    omega
  have hp := plate_sum hu hR hM2.le
  have h1 : (Ratio.wave l).sum (fun x c => c * u x) -
      (∑ y ∈ patch M, (u (slice (2 ^ l) y) - u (slice (2 ^ (l+1)) y))) / 2 ^ l =
      (∑ x ∈ box M, (lap (drop (2 ^ l)) x * u x - drop (2 ^ l) x * lap u x)) +
        ∑ x ∈ box M, drop (2 ^ l) x * lap u x := by
    rw [← sum_add_distrib, wave_sum l u hM, pow_succ' 2 l]
    rw [Nat.cast_pow, Nat.cast_ofNat] at hp
    rw [← hp, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [lap_drop]
    ring
  have h2 : ∑ k, ∑ x ∈ Radial.face k M, |Radial.current (drop (2 ^ l)) u k x| ≤
      75 * (2 ^ l * b) / M := by
    refine (sum_le_sum fun k _ => rim_bound hR hb (fun x k hx => hd x k (by omega)) hM2 k).trans
      (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have h3 : ∑ x ∈ box M, |drop (2 ^ l) x * lap u x| ≤
      125 / 2 * ∑' h, 2 ^ l * a (h + (l-1)) / 2 ^ (h + (l-1)) := by
    have h4 := strip_sum (n := l - 1) hR (g := fun x => |drop (2 ^ l) x * lap u x|)
      (fun _ => abs_nonneg _) (fun x hx => ?_) (fun h x hh hx => ?_) ha hs (box M)
    · simpa only [Nat.cast_pow, Nat.cast_ofNat] using h4
    · have h5 : drop (2 ^ l) x ≠ 0 := fun h => hx (by simp [h])
      constructor
      · by_contra h
        exact h5 (drop_side hR (by omega))
      · by_contra h
        exact h5 (drop_inner hR (by omega))
    · rw [abs_mul]
      exact mul_le_mul (abs_drop_le hR x) (hL h x hh hx) (abs_nonneg _) (by norm_num)
  rw [h1, add_comm]
  exact (abs_add_le _ _).trans (add_le_add ((abs_sum_le_sum_abs _ _).trans h3)
    ((green_box _ _ _).trans h2))

/-- The Laplace shell and the transverse flux. -/
theorem shell_flux : ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Site → ℝ) (l : ℕ) (b : ℝ) (a : ℕ → ℝ), 2 ≤ l →
    (∀ x, u (Ratio.turn x) = u x) →
    (∀ x, 2 ^ (l-1) ≤ rad x → |u x| ≤ b / rad x) →
    (∀ x k, 2 ^ (l-1) ≤ rad x → |u (x + step k) - u x| ≤ b / (rad x : ℝ) ^ 2) →
    (∀ h, 0 ≤ a h) →
    (∀ h x, l - 1 ≤ h → x ∈ Radial.shell h → |lap u x| ≤ a h / 8 ^ h) →
    Summable (fun h => a h / 2 ^ h) →
    Summable (fun y : ℤ × ℤ => u (slice (2 ^ l) y) - u (slice (2 ^ (l+1)) y)) →
    |(Ratio.wave l).sum (fun x c => c * u x) - Radial.flux u l| ≤
      C * ∑' h, 2 ^ l * a (h + (l-1)) / 2 ^ (h + (l-1)) := by
  refine ⟨125 / 2, by norm_num, fun u l b a hl hu h0 hd ha hL hs hy => ?_⟩
  have hb : 0 ≤ b := by
    let x : Site := slice (2 ^ (l-1)) (0, 0)
    have h1 : 2 ^ (l-1) ≤ rad x := by
      refine le_trans (le_of_eq ?_) (Radial.natAbs_le_rad x 0)
      change _ = (((2 ^ (l-1) : ℕ) : ℤ)).natAbs
      rw [Int.natAbs_natCast]
    have h2 : (0:ℝ) < rad x := Nat.cast_pos.mpr ((Nat.two_pow_pos _).trans_le h1)
    have h3 := (abs_nonneg _).trans (h0 x h1)
    rwa [le_div_iff₀ h2, zero_mul] at h3
  have h1 : Tendsto (fun M : ℕ => |(Ratio.wave l).sum (fun x c => c * u x) -
      (∑ y ∈ patch M, (u (slice (2 ^ l) y) - u (slice (2 ^ (l+1)) y))) / 2 ^ l|) atTop
      (𝓝 |(Ratio.wave l).sum (fun x c => c * u x) - Radial.flux u l|) :=
    (((hy.hasSum.comp tendsto_patch).div_const _).const_sub _).abs
  have h2 : Tendsto (fun M : ℕ => 125 / 2 * (∑' h, 2 ^ l * a (h + (l-1)) / 2 ^ (h + (l-1))) +
      75 * (2 ^ l * b) / (M:ℝ)) atTop
      (𝓝 (125 / 2 * (∑' h, 2 ^ l * a (h + (l-1)) / 2 ^ (h + (l-1))) + 0)) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).const_add _
  rw [add_zero] at h2
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [eventually_ge_atTop (2 ^ (l + 2))] with M hM
  exact shell_cube (by omega) hb hu hd ha hL hs hM

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
