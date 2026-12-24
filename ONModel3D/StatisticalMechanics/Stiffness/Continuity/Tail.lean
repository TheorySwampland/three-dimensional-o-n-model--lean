module

public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Peak
import Mathlib.Analysis.SpecificLimits.Normed

/-! The peaks tend to zero uniformly on a compact set where the three
characters of the frame are nowhere simultaneously trivial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity

open Filter MeasureTheory
open scoped Topology

theorem norm_one_add_sq {z : ℂ} (hz : ‖z‖ = 1) : ‖1 + z‖ ^ 2 = 4 - ‖1 - z‖ ^ 2 := by
  have h := normSq_one_sub z
  have h' := normSq_one_sub (-z)
  rw [sub_neg_eq_add,norm_neg,Complex.neg_re] at h'
  rw [Complex.sq_norm,Complex.sq_norm,h,h',hz]
  ring

namespace Frame

variable (F : Frame) (N : ℕ)

theorem bump_le {q : ℝ} {t : Torus}
    (h : ‖1 + wave F.a t‖ ^ 2 ≤ 4 * q ∧ ‖1 + wave F.b t‖ ^ 2 ≤ 4 ∨
      ‖1 + wave F.a t‖ ^ 2 ≤ 4 ∧ ‖1 + wave F.b t‖ ^ 2 ≤ 4 * q) :
    F.bump N t ≤ (2 * (N:ℝ) + 1) ^ 2 * q ^ N := by
  have hc : 0 < (N.centralBinom : ℝ) := Nat.cast_pos.mpr N.centralBinom_pos
  have h4 : (4:ℝ) ^ N ≤ (2 * N + 1) * N.centralBinom := by
    exact_mod_cast N.four_pow_le_two_mul_add_one_mul_centralBinom
  have hp : (‖1 + wave F.a t‖ ^ 2) ^ N * (‖1 + wave F.b t‖ ^ 2) ^ N ≤ (4 ^ N) ^ 2 * q ^ N := by
    rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · refine (mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) h1 N) (pow_le_pow_left₀ (sq_nonneg _) h2 N)
        (by positivity) (pow_nonneg ((sq_nonneg _).trans h1) N)).trans_eq ?_
      rw [mul_pow]
      ring
    · refine (mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) h1 N) (pow_le_pow_left₀ (sq_nonneg _) h2 N)
        (by positivity) (by positivity)).trans_eq ?_
      rw [mul_pow]
      ring
  have hq : 0 ≤ q := by
    rcases h with h | h
    · linarith [(sq_nonneg _).trans h.1]
    · linarith [(sq_nonneg _).trans h.2]
  rw [F.bump_eq,pow_mul,pow_mul,div_le_iff₀ (pow_pos hc 2)]
  refine hp.trans ?_
  have hs := pow_le_pow_left₀ (by positivity) h4 2
  calc
    _ ≤ ((2 * (N:ℝ) + 1) * N.centralBinom) ^ 2 * q ^ N :=
      mul_le_mul_of_nonneg_right hs (pow_nonneg hq N)
    _ = _ := by ring

theorem disk_radius_le (t : Torus) (x : Site) :
    disk (radius N * wave x t) ≤ 2 * ((N:ℝ) + 1) ^ 3 := by
  have hr := radius_nonneg N
  have h1 := radius_lt_one N
  have hn := norm_wave x t
  have hre : (wave x t).re ≤ 1 := (Complex.re_le_norm _).trans_eq hn
  have hd : 1 - radius N = 1 / ((N:ℝ) + 1) ^ 3 := by unfold radius; ring
  have hp : 0 < ((N:ℝ) + 1) ^ 3 := by positivity
  have hw := disk_denominator_pos (norm_resolvent_lt (v := x) (norm_radius N) t)
  rw [norm_real_mul hr hn,Complex.re_ofReal_mul] at hw
  rw [disk_mul hr h1 hn,div_le_iff₀ hw]
  have hm : (1 - radius N) * ((N:ℝ) + 1) ^ 3 = 1 := by rw [hd,div_mul_cancel₀ _ hp.ne']
  have h2 : (1 - radius N) ^ 2 ≤ 1 - 2 * (radius N * (wave x t).re) + radius N ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hre hr]
  calc
    1 - radius N ^ 2 ≤ 2 * (1 - radius N) := by nlinarith
    _ = 2 * ((N:ℝ) + 1) ^ 3 * (1 - radius N) ^ 2 := by linear_combination (-2 * (1 - radius N)) * hm
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

theorem disk_radius_away (hN : 1 ≤ N) {t : Torus} {x : Site} {η : ℝ} (hη : 0 < η)
    (h : η ≤ ‖1 - wave x t‖ ^ 2) :
    disk (radius N * wave x t) ≤ 4 / (η * ((N:ℝ) + 1) ^ 3) := by
  have hr := radius_nonneg N
  have h1 := radius_lt_one N
  have hn := norm_wave x t
  have hd : 1 - radius N = 1 / ((N:ℝ) + 1) ^ 3 := by unfold radius; ring
  have hp : 0 < ((N:ℝ) + 1) ^ 3 := by positivity
  have hm : (1 - radius N) * ((N:ℝ) + 1) ^ 3 = 1 := by rw [hd,div_mul_cancel₀ _ hp.ne']
  have hhalf : 1 / 2 ≤ radius N := by
    have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
    have h2 : (2:ℝ) ≤ ((N:ℝ) + 1) ^ 3 :=
      (by linarith : (2:ℝ) ≤ (N:ℝ) + 1).trans (le_self_pow₀ (by linarith) (by norm_num))
    nlinarith
  rw [Complex.sq_norm,normSq_one_sub,hn] at h
  have hw : η / 2 ≤ 1 - 2 * (radius N * (wave x t).re) + radius N ^ 2 := by
    nlinarith [sq_nonneg (1 - radius N)]
  rw [disk_mul hr h1 hn,div_le_div_iff₀ (by linarith) (by positivity)]
  calc
    (1 - radius N ^ 2) * (η * ((N:ℝ) + 1) ^ 3) ≤
        (2 * (1 - radius N)) * (η * ((N:ℝ) + 1) ^ 3) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = 4 * (η / 2) := by linear_combination (2 * η) * hm
    _ ≤ _ := by linarith

end Frame
end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity
end
