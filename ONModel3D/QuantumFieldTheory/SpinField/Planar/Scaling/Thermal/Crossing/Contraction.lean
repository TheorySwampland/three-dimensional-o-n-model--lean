module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Contraction.Observe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Contraction.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Box
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! A uniform strict relative power for the box sum. Consecutive
dyadic steps contract the larger of the scaled axial value and a
fixed fraction of the box sum. Integer interpolation compares the
result at any two radii, including the initial segment. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Contraction

open Critical Filter NonGaussian Threshold

variable {ν : Collision.State} {S : LatticeFamily} {f : RealTest} {m n N : ℕ} {z : ℝ}

private theorem dyadic (hstep : ∀ n ≥ m, budget ν (2*n) ≤ (2:ℝ)^z * budget ν n)
    (hn : m ≤ n) (j : ℕ) :
    budget ν (2^j*n) ≤ ((2:ℝ)^z)^j * budget ν n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',mul_assoc,pow_succ',mul_assoc]
    exact (hstep _ (hn.trans (Nat.le_mul_of_pos_left n (by positivity)))).trans
      (mul_le_mul_of_nonneg_left ih (by positivity))

private theorem relative_tail (hν : IsFreeBoundaryState betaChi ν)
    (hz : 0 ≤ z) (hstep : ∀ n ≥ m, budget ν (2*n) ≤ (2:ℝ)^z * budget ν n)
    (hn : 1 ≤ n) (hm : m ≤ n) (hN : n ≤ N) :
    boxSum ν N / boxSum ν n ≤
      (216 * (2:ℝ)^z * max pointDecayConstant 1) * ((N:ℝ)/n)^z := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near
    ((one_le_div hn').mpr (Nat.cast_le.mpr hN)) (one_lt_two (α := ℝ))
  have hi : N ≤ 2^(j+1)*n := by exact_mod_cast ((div_lt_iff₀ hn').mp hj').le
  have hb := ((div_le_div_of_nonneg_right (boxSum_mono hν hi)
    (by norm_num : (0:ℝ) ≤ 216)).trans (compares hν (hn.trans (hN.trans hi))).1).trans
    (dyadic hstep hm (j+1))
  have hu : ((2:ℝ)^z)^(j+1) ≤ 2^z * ((N:ℝ)/n)^z := by
    rw [pow_succ',Real.rpow_pow_comm zero_le_two]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hj hz) (by positivity)
  rw [div_le_iff₀ (boxSum_pos hν n)]
  have hp : 0 ≤ budget ν n :=
    (div_nonneg (boxSum_pos hν n).le (by norm_num : (0:ℝ) ≤ 216)).trans (compares hν hn).1
  have h := hb.trans (mul_le_mul hu (compares hν hn).2 hp (by positivity))
  exact ((div_le_iff₀ (by norm_num : (0:ℝ) < 216)).mp h).trans_eq (by ring)

private theorem extend (hν : IsFreeBoundaryState betaChi ν) (hm : 0 < m)
    {C : ℝ} (hC : 0 < C) (h : ∀ n N : ℕ, 1 ≤ n → m ≤ n → n ≤ N →
      boxSum ν N / boxSum ν n ≤ C * ((N:ℝ)/n)^z) :
    ∃ B > (0:ℝ), ∀ n N : ℕ, 1 ≤ n → n ≤ N →
      boxSum ν N / boxSum ν n ≤ B * ((N:ℝ)/n)^z := by
  have hs := slidingConstant_pos
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  refine ⟨C * (slidingConstant * (m:ℝ)^2),by positivity,fun n N hn hN => ?_⟩
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have ht := h (m*n) (m*N) (hn.trans (Nat.le_mul_of_pos_left _ hm))
    (Nat.le_mul_of_pos_right _ hn) (Nat.mul_le_mul_left _ hN)
  rw [Nat.cast_mul,Nat.cast_mul,mul_div_mul_left _ _ hm'.ne'] at ht
  have hu := Record.Axis.quadratic hν hn (Nat.le_mul_of_pos_left _ hm)
  rw [Nat.cast_mul,mul_div_cancel_right₀ _ hn'.ne'] at hu
  calc
    _ ≤ boxSum ν (m*N) / boxSum ν n :=
      div_le_div_of_nonneg_right (boxSum_mono hν (Nat.le_mul_of_pos_left _ hm))
        (boxSum_pos hν _).le
    _ = (boxSum ν (m*N) / boxSum ν (m*n)) * (boxSum ν (m*n) / boxSum ν n) :=
      (div_mul_div_cancel₀ (boxSum_pos hν _).ne').symm
    _ ≤ _ := (mul_le_mul ht hu (div_nonneg (boxSum_pos hν _).le (boxSum_pos hν _).le)
      (by positivity)).trans_eq (by ring)

/-- A test at the separated two-point level, without requiring
scaling of any limiting law or choosing its exponent. -/
theorem upper_of_excluded (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (ht : Excluded ν S f) :
    ∃ η C : ℝ, 0 < η ∧ η ≤ 1/8 ∧ 0 < C ∧ ∀ n N : ℕ, 1 ≤ n → n ≤ N →
      boxSum ν N / boxSum ν n ≤ C * ((N:ℝ)/n)^(2-η) := by
  obtain ⟨A,hA,hA',h⟩ := step hν hS hf ht
  have ha := two_pos.trans_le hA
  have hx : Real.logb 2 A < 2 :=
    (Real.logb_lt_iff_lt_rpow one_lt_two ha).mpr (by simpa only [Real.rpow_two] using
      (show A < (2:ℝ)^2 by linarith only [hA']))
  let η := min (1/8:ℝ) (2 - Real.logb 2 A)
  have hη : 0 < η := lt_min (by norm_num) (sub_pos.mpr hx)
  have hη' : η ≤ 1/8 := min_le_left ..
  have hc : A ≤ (2:ℝ)^(2-η) := by
    exact (Real.rpow_logb two_pos (by norm_num) ha).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_le one_le_two
        (by linarith only [show η ≤ 2 - Real.logb 2 A from min_le_right ..]))
  obtain ⟨m,hm⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and h)
  have hs (n : ℕ) (hn : m ≤ n) : budget ν (2*n) ≤ (2:ℝ)^(2-η) * budget ν n := by
    have hp := (div_nonneg (boxSum_pos hν n).le (by norm_num : (0:ℝ) ≤ 216)).trans
      (compares hν (hm n hn).1).1
    exact (hm n hn).2.trans (mul_le_mul_of_nonneg_right hc hp)
  have hd : 0 < max pointDecayConstant 1 := one_pos.trans_le (le_max_right ..)
  obtain ⟨C,hC,hb⟩ := extend hν (hm m le_rfl).1
    (C := 216 * (2:ℝ)^(2-η) * max pointDecayConstant 1) (by positivity)
    (z := 2-η) (fun _ _ hn hmn hN => relative_tail hν (by linarith only [hη']) hs hn hmn hN)
  exact ⟨η,C,hη,hη',hC,hb⟩

/-- A failure of the strict relative exponent produces a genuine
Coulomb covariance on a single nontrivial separated limit. -/
theorem criterion (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0) :
    Excluded ν S f ↔ ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ n N : ℕ, 1 ≤ n → n ≤ N →
      boxSum ν N / boxSum ν n ≤ C * ((N:ℝ)/n)^(2-η) := by
  constructor
  · intro h
    obtain ⟨η,C,hη,_,hC,hb⟩ := upper_of_excluded hν hS hf h
    exact ⟨η,C,hη,hC,hb⟩
  rintro ⟨η,C,hη,hC,hb⟩
  exact excluded_of_upper hν hS hf hη hC hb

theorem relative_upper (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ η C : ℝ, 0 < η ∧ η ≤ 1/8 ∧ 0 < C ∧ ∀ n N : ℕ, 1 ≤ n → n ≤ N →
      boxSum ν N / boxSum ν n ≤ C * ((N:ℝ)/n)^(2-η) := by
  let S : LatticeFamily := latticeField (fun _ => ⟨1,zero_lt_one⟩)
  have hS : IsRawField S := isLatticeField _
  exact upper_of_excluded hν hS plateau_ne_zero (excluded_of_twist hν hS plateau_ne_zero ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Contraction
