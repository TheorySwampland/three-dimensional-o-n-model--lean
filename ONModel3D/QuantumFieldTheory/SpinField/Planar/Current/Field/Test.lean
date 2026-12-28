module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Interval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Dose
import Mathlib.Tactic.FieldSimp

/-! The box-normalized field test from the harmonic calibration and its
local slope estimate. Compare *prescribed magnetization levels* at two
dyadic radii. This avoids selecting a largest integer radius, and needs
calibration only at the two ends of the interval. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field

open NonGaussian Threshold Qualification
open IntegerCharge.Growth.History (State)

variable {ν : State} {δ A a c C B : ℝ} {h : ℝ} {s t : ℕ}

/-- A relative lower power for the true second-charge sum supplies the
fixed dilation used to cross a factor two in the harmonic. -/
theorem work_of_history (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hA : 1 ≤ A)
    (hy : ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j))
    (ha : 0 < a) (hc : 0 < c) (hC : 0 < C)
    (hcal : ∀ j : ℕ, ∀ v : ℝ, 0 < v →
      magnet v = a * Real.sqrt (boxDensity ν (2^j)) →
      c * amplitude ν (2^j) ≤ harmonic v ∧ harmonic v ≤ C * amplitude ν (2^j))
    (hslope : ∀ b : ℝ, 0 < b → ∃ D : ℝ, 0 < D ∧ ∀ j : ℕ, ∀ v : ℝ, 0 < v →
      b * Real.sqrt (boxDensity ν (2^j)) ≤ magnet v →
      magnet v ≤ a * Real.sqrt (boxDensity ν (2^j)) →
      work (2^j) v ≤ 1 → Slope (2^j) v D) :
    ∃ q : ℝ, 0 < q ∧ ∀ j : ℕ, ∀ v : ℝ, 0 < v →
      magnet v = a * Real.sqrt (boxDensity ν (2^j)) → q ≤ work (2^j) v := by
  let ε := min (1/2) (c / (2*C))
  have hε : 0 < ε := by unfold ε; positivity
  have hε' : ε < 1 := lt_of_le_of_lt (min_le_left ..) (by norm_num)
  obtain ⟨k,e,he,hdrop⟩ := harmonic_drop hν hδ hA hy hε
  obtain ⟨D,hD,hd⟩ := hslope (a * Real.sqrt e) (by positivity)
  have hp := Real.log_pos one_lt_two
  refine ⟨min 1 ((Real.log 2 / (8*D))^8),by positivity,fun j v hv hm => ?_⟩
  obtain ⟨hamp,he',hsmall⟩ := hdrop j
  have hu (i : ℕ) := boxDensity_pos hν (by positivity : 0 < (2 : ℕ)^i)
  let b := a * Real.sqrt (boxDensity ν (2^(j+k)))
  have hb : 0 < b := mul_pos ha (Real.sqrt_pos.mpr (hu _))
  have hb' : b < magnet v := by
    rw [hm]
    exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (hu _).le
      (hsmall.trans_lt (mul_lt_of_lt_one_left (hu _) hε'))) ha
  obtain ⟨w,hw,hwv,hw'⟩ := attain_fraction hv (div_pos hb (magnet_pos hv))
    ((div_lt_one (magnet_pos hv)).mpr hb')
  rw [div_mul_cancel₀ _ (magnet_pos hv).ne'] at hw'
  refine work_lower (show 0 < (2 : ℕ)^j by positivity) hD hw hwv.le ?_ ?_
  · have hlow := (hcal j v hv hm).1
    have hhigh := (hcal (j+k) w hw hw').2
    have hce : 2*C*ε ≤ c := (le_div_iff₀' (by positivity)).mp (min_le_right ..)
    calc
      _ ≤ 2 * (C * (ε * amplitude ν (2^j))) := mul_le_mul_of_nonneg_left
        (hhigh.trans (mul_le_mul_of_nonneg_left hamp hC.le)) (by norm_num)
      _ = 2*C*ε * amplitude ν (2^j) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hce (amplitude_pos hν _).le).trans hlow
  · intro u hu' hwork
    have hu₀ := hw.trans_le hu'.1
    refine hd j u hu₀ ?_ ((magnet_mono hu₀ hu'.2).trans_eq hm) hwork
    refine le_trans ?_ (magnet_mono hw hu'.1)
    rw [hw',mul_assoc,← Real.sqrt_mul he.le]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he') ha.le

/-- At a prescribed magnetization level, lower work bounds the transverse
susceptibility. If the dose never reaches that level, it already passes. -/
theorem test_of_work (hν : IsFreeBoundaryState betaChi ν) (hs : 1 ≤ s)
    (ha : 0 < a) {q : ℝ} (hq : 0 < q)
    (hw : ∀ v : ℝ, 0 < v → magnet v = a * Real.sqrt (boxDensity ν s) → q ≤ work s v) :
    magnet (dose ν s) ≤ max a (a^2 / q) * Real.sqrt (boxDensity ν s) := by
  have hu := boxDensity_pos hν hs
  have hb := Real.sqrt_pos.mpr hu
  have hh := dose_pos hν hs
  have hm := magnet_pos hh
  rcases le_or_gt (magnet (dose ν s)) (a * Real.sqrt (boxDensity ν s)) with h|h
  · exact h.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hb.le)
  obtain ⟨v,hv,hvh,he⟩ := attain_fraction hh (div_pos (mul_pos ha hb) hm) ((div_lt_one hm).mpr h)
  rw [div_mul_cancel₀ _ hm.ne'] at he
  have ht := (div_le_div_iff₀ hh hv).mp (magnet_ratio_anti hv hvh.le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) hb.le)
  rw [div_mul_eq_mul_div,le_div_iff₀ hq]
  calc
    _ ≤ magnet (dose ν s) * work s v := mul_le_mul_of_nonneg_left (hw v hv he) hm.le
    _ = (magnet (dose ν s) * v) * magnet v * (s : ℝ)^3 := by unfold work; ring
    _ ≤ (magnet v * dose ν s) * magnet v * (s : ℝ)^3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (magnet_pos hv).le) (by positivity)
    _ = _ := by
      rw [he,dose]
      have hp : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
      field_simp

theorem dose_anti (hν : IsFreeBoundaryState betaChi ν) (ht : 1 ≤ t) (hts : t ≤ s) :
    dose ν s ≤ dose ν t := by
  have hs := ht.trans hts
  have h := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg t)
    (Nat.cast_le.mpr hts : (t : ℝ) ≤ s) 3) (boxSum_mono hν hts)
    (boxSum_pos hν _).le (by positivity)
  apply le_of_sq_le_sq _ (dose_pos hν ht).le
  apply le_of_mul_le_mul_right _ (mul_pos (show 0 < (t : ℝ)^3 by positivity) (boxSum_pos hν t))
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq ?_
  rw [← mul_assoc,← mul_assoc,dose_sq hν hs,dose_sq hν ht]

theorem test_of_dyadic (hν : IsFreeBoundaryState betaChi ν) (hB : 0 < B)
    (ht : ∀ j : ℕ, magnet (dose ν (2^j)) ≤ B * Real.sqrt (boxDensity ν (2^j))) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ s : ℕ, 1 ≤ s →
      magnet (dose ν s) ≤ D * Real.sqrt (boxDensity ν s) := by
  refine ⟨max 1 (B * Real.sqrt 8),le_max_left ..,fun s hs => ?_⟩
  let j := Nat.log 2 s
  let t := (2 : ℕ)^j
  have ht₀ : 0 < t := by unfold t; positivity
  have hts : t ≤ s := Nat.pow_log_le_self _ (by omega)
  have hst : s ≤ 2 * t := by
    rw [show 2*t = 2^(Nat.log 2 s+1) by rw [pow_succ']]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) s).le
  have hu : boxDensity ν t ≤ 8 * boxDensity ν s := by
    rw [boxDensity,boxDensity,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have hR : (s : ℝ)^3 ≤ (2 * (t : ℝ))^3 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hst) _
    exact (mul_le_mul (boxSum_mono hν hts) hR (by positivity) (boxSum_pos hν s).le).trans_eq
      (by ring)
  refine ((magnet_mono (dose_pos hν hs) (dose_anti hν ht₀ hts)).trans (ht j)).trans ?_
  have he := Real.sqrt_le_sqrt hu
  rw [Real.sqrt_mul (by norm_num)] at he
  refine (mul_le_mul_of_nonneg_left he hB.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (Real.sqrt_nonneg _)

theorem test_of_history (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hA : 1 ≤ A)
    (hy : ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j))
    (ha : 0 < a) (hc : 0 < c) (hC : 0 < C)
    (hcal : ∀ j : ℕ, ∀ v : ℝ, 0 < v →
      magnet v = a * Real.sqrt (boxDensity ν (2^j)) →
      c * amplitude ν (2^j) ≤ harmonic v ∧ harmonic v ≤ C * amplitude ν (2^j))
    (hslope : ∀ b : ℝ, 0 < b → ∃ D : ℝ, 0 < D ∧ ∀ j : ℕ, ∀ v : ℝ, 0 < v →
      b * Real.sqrt (boxDensity ν (2^j)) ≤ magnet v →
      magnet v ≤ a * Real.sqrt (boxDensity ν (2^j)) →
      work (2^j) v ≤ 1 → Slope (2^j) v D) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ s : ℕ, 1 ≤ s →
      magnet (dose ν s) ≤ B * Real.sqrt (boxDensity ν s) := by
  obtain ⟨q,hq,hw⟩ := work_of_history hν hδ hA hy ha hc hC hcal hslope
  exact test_of_dyadic hν (lt_max_of_lt_left ha) fun j =>
    test_of_work hν (show 0 < (2 : ℕ)^j by positivity) ha hq (hw j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field
