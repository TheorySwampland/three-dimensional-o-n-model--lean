module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Completion.Payment
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Comparison
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Positive

/-! An axial value comparable with the density gives the same
comparison at every fixed multiple. A single free box then
certifies a lower bound on all sufficiently large periodic graphs. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Completion

open Filter NonGaussian Threshold StatisticalMechanics PhaseDiagram
open XY (freeState)
open PhaseDiagram.Threshold (Side Cube)
open Scaling.Thermal.Length
open Weak (level level_pos level_sq)
open Critical (pointDecayConstant pointDecayConstant_pos)
open Bridge (response)
open Region (place graph)

variable {c : ℝ} {s i : ℕ}

theorem axial_double (hs : 1 ≤ s) (h : 2 * X betaChi s ≤ X betaChi (2*s)) :
    (1/432) * level betaChi s ^ 2 ≤ Critical.Drop.axial (freeState betaChi) s := by
  have hb := in_band critical.property
  have hu : X betaChi s ≤ X betaChi (2*s) / 2 := by linarith only [h]
  refine le_trans ?_ (axial_lower_of_half free_at_chi (by omega : 0 < 2*s) (by omega) hu)
  rw [level_sq hb,Nat.cast_mul,Nat.cast_two]
  change _ ≤ (1/54) * (X betaChi (2*s) / (2*(s:ℝ))^3)
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mono hb (by omega : s ≤ 2*s)) (by positivity)) (by positivity)).trans_eq (by ring)

theorem axial_multiple (hc : 0 < c) (L : ℕ) :
    ∃ d : ℝ, 0 < d ∧ ∀ i : ℕ,
      c * level betaChi (2^i)^2 ≤ Critical.Drop.axial (freeState betaChi) (2^i) →
      d * level betaChi (2^i)^2 ≤ Critical.Drop.axial (freeState betaChi) (L*2^i) := by
  have hb := in_band critical.property
  have hC := pointDecayConstant_pos
  obtain ⟨d,hd,h⟩ := propagate_lower (axial_nonneg free_at_chi)
    (axial_antitone free_at_chi) (axial_logConvex free_at_chi) hc
    (b := pointDecayConstant * (2:ℝ)^3) (by positivity) (L*2)
  let e := Critical.Drop.axial (freeState betaChi) L / level betaChi 1 ^ 2
  have he : 0 < e := div_pos (Bridge.Arm.spinTwoPoint_pos betaChi_pos _)
    (pow_pos (level_pos hb le_rfl) _)
  refine ⟨min d e,lt_min hd he,?_⟩
  rintro (_|j) hi
  · rw [pow_zero,mul_one]
    exact (le_div_iff₀ (pow_pos (level_pos hb le_rfl) _)).mp (min_le_right d e)
  rw [pow_succ' (2:ℕ) j] at hi ⊢
  have ht : 1 ≤ (2:ℕ)^j := one_le_pow₀ one_le_two
  have hp := pow_pos (level_pos hb (by omega : 1 ≤ 2*2^j)) 2
  refine (mul_le_mul_of_nonneg_right (min_le_left d e) hp.le).trans ?_
  rw [← mul_assoc L]
  refine h (2^j) _ hp ?_ hi
  rw [level_sq hb]
  simpa only [Nat.cast_two,boxSum_eq,X] using axial_upper_of_le_mul free_at_chi
    (M := 2) (r := 2^j) (R := 2*2^j) ht (by omega) le_rfl

theorem periodic_lower (y : Site) :
    ∀ᶠ P : Side in atTop, ∀ o : Cube P, spinTwoPoint (freeState betaChi) y / 2 ≤
      response (Region.graph P) 1 (place o y) o := by
  have ht := Bridge.tendsto_freeResponse betaChi_pos.le eventually_subset_box 0 y
  rw [sub_zero] at ht
  have hp := Bridge.Arm.spinTwoPoint_pos betaChi_pos y
  obtain ⟨n,hn,he⟩ := ((eventually_subset_box ({0,y} : Finset Site)).and
    (ht.eventually (lt_mem_nhds (half_lt_self hp)))).exists
  have ha : (0:Site) ∈ box n := hn (by simp)
  have hy : y ∈ box n := hn (by simp)
  rw [Bridge.freeResponse,dite_eq_left ⟨ha,hy⟩] at he
  filter_upwards [Susceptibility.Kernel.tendsto_side.eventually
    (eventually_gt_atTop (2*n))] with P hP o
  have hq : Fresh (ball n o) 1 := ⟨zero_le_one,le_rfl,fun _ _ => rfl⟩
  have hu := Region.embed hP hq ⟨0,ha⟩ ⟨y,hy⟩
  have heq : place o 0 = o := by simp [place]
  rw [Bridge.response_comm]
  exact he.le.trans (by simpa only [heq] using hu)

theorem far_upper (hs : 1 ≤ s) {y : Site} (hy : y ∉ box s) :
    2 * spinTwoPoint (freeState betaChi) y ≤
      (2 * pointDecayConstant) * level betaChi s ^ 2 := by
  rw [level_sq (in_band critical.property),mul_assoc,← mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((twoPoint_le_axial_of_notMem free_at_chi hy).trans
    (axial_upper free_at_chi hs)) zero_le_two

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Completion
