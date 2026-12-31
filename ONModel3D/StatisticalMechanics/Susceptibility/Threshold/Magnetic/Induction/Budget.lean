module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Odd.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Odd.Saving

/-! A sparse average saves two powers of its width in the sixth norm.
The exact magnetic weight loses at most seven quarters of a power.
The remaining quarter absorbs the growth constant once at the chosen width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Induction

open QuantumFieldTheory.SpinField MeasureTheory
open Planar.Stress.Fixed.Construction.Displacement
open Planar.Stress.Fixed.Construction.Displacement.Odd
open Direction (Growth weight_self weight_mul weight_nonneg)

variable {β A C G M : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {d r s b : ℕ}

theorem choose_width (C G : ℝ) :
    ∃ d : ℕ, Small 2 C d ∧ G * (width d : ℝ)^(7/4:ℝ) ≤ (width d : ℝ)^2 := by
  let K : ℝ := (4 * 64^2)^6 * (C+C^2)
  obtain ⟨d,hd⟩ := exists_nat_gt (max K (G^4))
  let u := 2*(d:ℝ)+1
  have hu : 1 ≤ u := le_add_of_nonneg_left (by positivity)
  have hdu : (d:ℝ) ≤ u := by unfold u; linarith [Nat.cast_nonneg (α := ℝ) d]
  have hw : (width d:ℝ) = 64 * u := by unfold width u; push_cast; rfl
  have hw₀ : 0 < (width d:ℝ) := Nat.cast_pos.mpr (by have := width_ge d; omega)
  refine ⟨d,?_,?_⟩
  · have hk : K ≤ u^3 := ((le_max_left ..).trans hd.le).trans
      (hdu.trans (le_self_pow₀ hu (by decide)))
    rw [Odd.Small,hw,count_eq,Real.rpow_ofNat]
    calc
      _ = K * u^12 := by unfold K; ring
      _ ≤ u^3 * u^12 := mul_le_mul_of_nonneg_right hk (by positivity)
      _ = (u^3)^5 := by ring
  · have hq : G ≤ (width d:ℝ)^(1/4:ℝ) := by
      refine le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity) ?_
      rw [show (1/4:ℝ) = ((4:ℕ):ℝ)⁻¹ by norm_num,Real.rpow_inv_natCast_pow hw₀.le (by decide)]
      rw [hw]
      exact ((le_max_right ..).trans hd.le).trans (hdu.trans
        (le_mul_of_one_le_left (by positivity) (by norm_num)))
    refine (mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ (width d:ℝ)^(7/4:ℝ))).trans_eq ?_
    rw [← Real.rpow_add hw₀,show (1/4:ℝ)+7/4 = 2 by norm_num,Real.rpow_ofNat]

theorem near [NonGaussian.IsBoundaryPhase β] (hν : IsFreeBoundaryState β ν)
    (hg : Growth ν G) (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ b*r)
    (hA : Real.sqrt (2*C) * (G * (b:ℝ)^(7/4:ℝ)) ≤ A) (hM : 0 ≤ M) :
    Real.sqrt (2*C) * M ≤ A * Direction.weight ν true r s * M := by
  have hb : (s:ℝ) / r ≤ b := (div_le_iff₀ (Nat.cast_pos.mpr hr)).mpr (by exact_mod_cast hs)
  have h := hg.bound true r r s hr hrs
  rw [weight_self hν true hr] at h
  have hw := h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hb (by norm_num : (0:ℝ) ≤ 7/4)) hg.pos.le)
    (weight_nonneg ..))
  refine mul_le_mul_of_nonneg_right ?_ hM
  refine (le_mul_of_one_le_right (Real.sqrt_nonneg _) hw).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hA (weight_nonneg ..)

theorem wide [NonGaussian.IsBoundaryPhase β] (hν : IsFreeBoundaryState β ν)
    (hg : Growth ν G) (hr : 0 < r) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hd : G * (width d:ℝ)^(7/4:ℝ) ≤ (width d:ℝ)^2) :
    A * Direction.weight ν true (width d*r) s * quota d 2 M ≤ A * Direction.weight ν true r s * M / 4 := by
  have hw : 0 < width d := lt_of_lt_of_le (by decide) (width_ge d)
  have hwr := Nat.mul_pos hw hr
  have ht := hg.bound true r r (width d*r) hr (Nat.le_mul_of_pos_left _ hw)
  rw [weight_self hν true hr,Nat.cast_mul,mul_div_cancel_right₀ _
    (Nat.cast_pos.mpr hr : 0 < (r:ℝ)).ne'] at ht
  have h := mul_le_mul_of_nonneg_right (ht.trans (mul_le_mul_of_nonneg_right hd
    (weight_nonneg ..))) (weight_nonneg ν true (width d*r) s)
  rw [one_mul,mul_assoc,weight_mul hν true r s hwr] at h
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hA)
    (by unfold quota; positivity : 0 ≤ quota d 2 M)).trans_eq ?_
  rw [quota, Real.rpow_ofNat]
  field_simp

theorem half (hg : Growth ν G) (hA : 0 ≤ A) (hM : 0 ≤ M) (hs : 2 ≤ s)
    (ht : 4 * (3 * rate * width d) * (G * (3:ℝ)^(7/4:ℝ)) ≤ b) (hfar : b*r ≤ s) :
    (3 * rate * reach d r / s) * (A * Direction.weight ν true r (s/2) * M) ≤
      A * Direction.weight ν true r s * M / 4 := by
  have hh : 0 < ((s/2:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have hq : (s:ℝ) / (s/2:ℕ) ≤ 3 := (div_le_iff₀ hh).mpr (by
    exact_mod_cast (show s ≤ 3*(s/2) by omega))
  have hg' := hg.pos
  have hw := (hg.bound true r (s/2) s (by omega) (by omega)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hq (by norm_num : (0:ℝ) ≤ 7/4)) hg'.le)
      (weight_nonneg ..))
  have hp := rate_pos
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr (by omega)
  let H := G * (3:ℝ)^(7/4:ℝ)
  have hH : 0 ≤ H := by unfold H; positivity
  have hcost : 3 * rate * reach d r / s * H ≤ (1:ℝ)/4 := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ hs' (by norm_num),one_mul]
    have hr₀ : (reach d r:ℝ) ≤ width d * (r:ℝ) := by exact_mod_cast reach_le d r
    have hb : (b:ℝ)*r ≤ s := by exact_mod_cast hfar
    have h₁ := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg r)
    have h₂ := mul_le_mul_of_nonneg_left hr₀ (show 0 ≤ 4 * (3 * rate) * H by positivity)
    change 4 * (3 * rate * width d) * H * r ≤ b * (r:ℝ) at h₁
    linarith only [hb,h₁,h₂]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hw hA) hM) (by positivity : 0 ≤ 3 * rate * reach d r / s)).trans ?_
  have h := mul_le_mul_of_nonneg_right hcost (mul_nonneg
    (mul_nonneg hA (weight_nonneg ν true r s)) hM)
  unfold H at h
  linarith only [h]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Induction
end
