module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Split.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Split.Window
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Rest.Cover
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor.Kernel
import Mathlib.Tactic.FieldSimp

/-! A fixed dilation puts the whole test shell beyond the distance
where the unperturbed spin pair exceeds half the squared magnetization.
Both intervening rows then have order at most the box susceptibility. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Split

open NonGaussian Threshold StatisticalMechanics
open IntegerCharge.Growth.History (State)
open PhaseDiagram.Decay.Tensor (shell card_box_le)
open Charge.Tail (radius)
open Critical (slidingConstant slidingConstant_pos pointDecayConstant pointDecayConstant_pos)
open Scaling.Record.Axis (density_upper quadratic)

variable {ν : State} {a d h : ℝ} {L r K : ℕ}

theorem choose_dilation (ha : 0 < a) (hd : 0 < d) (R₀ : ℕ) :
    ∃ k : ℕ, R₀ ≤ 2^k ∧ 1 ≤ d * (2 : ℝ)^k ∧
    pointDecayConstant * slidingConstant ≤ a^2 / 2 * (d * (2 : ℝ)^k) := by
  let D := pointDecayConstant * slidingConstant
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt
    (max (R₀ : ℝ) (max (1/d) (D / (a^2 / 2 * d)))) (by norm_num : (1 : ℝ) < 2)
  have h₀ := (le_max_left ..).trans hk.le
  have h₁ := (le_max_left ..).trans ((le_max_right ..).trans hk.le)
  have h₂ := (le_max_right ..).trans ((le_max_right ..).trans hk.le)
  refine ⟨k,by exact_mod_cast h₀, (div_le_iff₀' hd).mp h₁,?_⟩
  rw [← mul_assoc]
  exact (div_le_iff₀' (by positivity)).mp h₂

theorem shell_far (hν : IsFreeBoundaryState betaChi ν) (hr : 1 ≤ r)
    (hd : 1 ≤ d * K)
    (hsmall : pointDecayConstant * slidingConstant ≤ a^2 / 2 * (d * K))
    (hm : magnet h = a * Real.sqrt (boxDensity ν r)) :
    ∀ x ∈ shell d L (K*r), twoPoint ν x ≤ magnet h ^ 2 / 2 := by
  intro x hx
  have hp := pointDecayConstant_pos
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have ht : d * K * (r : ℝ) ≤ radius x := by
    rw [mul_assoc,← Nat.cast_mul]
    exact (Finset.mem_filter.mp hx).2
  have hx' : r ≤ radius x := Nat.cast_le.mp
    ((le_mul_of_one_le_left hr'.le hd).trans ht)
  have hxr : 0 < (radius x : ℝ) := Nat.cast_pos.mpr (hr.trans hx')
  obtain ⟨i,hi⟩ := PhaseDiagram.Decay.Growth.exists_coord x
  have ht' := twoPoint_le_axial hν x i
  rw [hi] at ht'
  have hu := boxDensity_pos hν hr
  have hg := axial_upper hν (hr.trans hx')
  rw [mul_div_assoc] at hg
  refine (ht'.trans hg).trans
    ((mul_le_mul_of_nonneg_left (density_upper hν hr hx') hp.le).trans ?_)
  rw [hm,mul_pow,Real.sq_sqrt hu.le,← div_mul_eq_mul_div,← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hu.le
  rw [← mul_div_assoc,div_le_iff₀ hxr]
  exact (mul_le_mul_of_nonneg_right hsmall hr'.le).trans ((mul_assoc _ _ _).le.trans
    (mul_le_mul_of_nonneg_left ht (by positivity)))

/-- Any injectively reindexed row in the enlarged cube is covered. -/
theorem row (hν : IsFreeBoundaryState betaChi ν) (hr : 1 ≤ r) (hK : 1 ≤ K)
    (hh : 0 < h) (hm : magnet h = a * Real.sqrt (boxDensity ν r))
    (s : Finset Site) (f : Site → Site) (hi : Function.Injective f)
    (hf : ∀ x ∈ s, f x ∈ box (K*r)) :
    ∑ x ∈ s, twoPoint (state h) (f x) ≤
      (slidingConstant * K^2 + 27 * K^3 * a^2) * boxSum ν r := by
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hu := boxDensity_pos hν hr
  have h₁ : s.image f ⊆ box (K*r) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact hf x hx
  have h₂ := (div_le_iff₀ (boxSum_pos hν r)).mp
    (quadratic hν hr (Nat.le_mul_of_pos_left r hK))
  rw [Nat.cast_mul,mul_div_cancel_right₀ _ hr'.ne'] at h₂
  rw [← Finset.sum_image hi.injOn]
  refine (Finset.sum_le_sum_of_subset_of_nonneg h₁ (fun x _ _ => pair_nonneg hh x)).trans
    ((Finset.sum_le_sum fun x _ => (field_bounds hν hh x).2.1).trans ?_)
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,add_mul]
  refine add_le_add h₂ ((mul_le_mul_of_nonneg_right (card_box_le hK hr) (sq_nonneg _)).trans_eq ?_)
  rw [hm,mul_pow,Real.sq_sqrt hu.le,boxDensity]
  field_simp

theorem shell_upper (hν : IsFreeBoundaryState betaChi ν) (a d : ℝ) (K L : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ r : ℕ, 1 ≤ r → ∀ h : ℝ, 0 < h →
      magnet h = a * Real.sqrt (boxDensity ν r) →
      (∀ x ∈ shell d L (K*r), twoPoint ν x ≤ magnet h ^ 2 / 2) →
      magnet h ^ 2 * (∑ x ∈ shell d L (K*r), ∑ y ∈ shell d L (K*r),
        Bridge.fourPoint ν x y 0 0) ≤ D * harmonic h * boxSum ν r ^ 2 := by
  let M := L*K + L*K + 1
  have hM : 1 ≤ M := Nat.succ_pos _
  have hp := slidingConstant_pos
  have hM' : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  let B := slidingConstant * M^2 + 27 * M^3 * a^2
  have hb : 0 < B := by unfold B; positivity
  refine ⟨64*B^2,by positivity,fun r hr h hh hm hfar => ?_⟩
  let S := shell d L (K*r)
  have hs (x : Site) (hx : x ∈ S) : x ∈ box (L*K*r) := by
    rw [mul_assoc]
    exact (Finset.mem_filter.mp hx).1
  have hd := row hν hr hM hh hm S id Function.injective_id
    (fun x hx => Critical.Cut.box_subset (Nat.mul_le_mul_right r (by unfold M; omega)) (hs x hx))
  have hg (y : Site) (hy : y ∈ S) := row hν hr hM hh hm S (fun x => y-x)
    sub_right_injective fun x hx => by
      apply Critical.Cut.box_subset (show L*K*r + L*K*r ≤ M*r by
        rw [← add_mul]; exact Nat.mul_le_mul_right r (Nat.le_succ _))
      exact PhaseDiagram.Decay.Far.sub_mem_box (hs y hy) (hs x hx)
  exact (transfer hν hh (mul_nonneg hb.le (boxSum_pos hν r).le) hfar hd hg).trans_eq
    (by unfold B; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Split
