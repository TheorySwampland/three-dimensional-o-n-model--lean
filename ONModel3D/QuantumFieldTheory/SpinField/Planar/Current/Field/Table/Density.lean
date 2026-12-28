module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Four.Separated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Table.Mirror

/-! Uniform ordinary bounds at two different distance cutoffs. Only
the smaller cutoff depends on the strength of the auxiliary dipoles.
The same constant controls all sites in a six-radius window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Table

open NonGaussian Threshold
open IntegerCharge.Growth.History (State)
open Scaling.Record.Axis (both_of_charge_history density_lower density_upper)
open Critical (pointDecayConstant pointDecayConstant_pos slidingConstant slidingConstant_pos)
open Charge.Tail (radius radius_le)
open StatisticalMechanics.PhaseDiagram.Decay (axis)

variable {ν : State} {δ A c L h : ℝ}

def loss (m : ℕ) := 1 + pointDecayConstant * ((2:ℝ)^m)^3

theorem loss_one (m : ℕ) : 1 ≤ loss m := by
  have hp := pointDecayConstant_pos
  exact le_add_of_nonneg_right (by positivity)

theorem loss_pos (m : ℕ) : 0 < loss m := zero_lt_one.trans_le (loss_one m)

theorem inner_density (hν : IsFreeBoundaryState betaChi ν) (i m : ℕ) :
    boxDensity ν (2^i) ≤ ((2:ℝ)^m)^3 * boxDensity ν (2^(i+m)) := by
  have hu := boxSum_mono hν (Nat.pow_le_pow_right
    (by decide : 0 < 2) (Nat.le_add_right i m))
  rw [boxDensity,boxDensity,Nat.cast_pow,Nat.cast_pow,Nat.cast_two,pow_add (2:ℝ)]
  exact (div_le_div_of_nonneg_right hu (by positivity)).trans_eq (by field_simp)

theorem outer_ordinary (hν : IsFreeBoundaryState betaChi ν) (hh : 0 < h) (i m : ℕ)
    (hm : magnet h ≤ Real.sqrt (boxDensity ν (2^(i+m))))
    (z : Site) (hz : 2^i ≤ radius z) :
    twoPoint (state h) z ≤ loss m * boxDensity ν (2^(i+m)) := by
  have hp := pointDecayConstant_pos
  have hu := boxDensity_pos hν (show 0 < (2:ℕ)^(i+m) by positivity)
  obtain ⟨a,ha⟩ := radius_coord z
  have ht := (twoPoint_le_axial hν z a).trans
    ((axial_antitone hν (hz.trans_eq ha.symm)).trans (axial_upper hν (by positivity)))
  rw [mul_div_assoc] at ht
  have h₁ := ht.trans (mul_le_mul_of_nonneg_left (inner_density hν i m) hp.le)
  have h₂ := pow_le_pow_left₀ (magnet_pos hh).le hm 2
  rw [Real.sq_sqrt hu.le] at h₂
  exact (field_bounds hν hh z).2.1.trans ((add_le_add h₁ h₂).trans_eq (by unfold loss; ring))

theorem inner_ordinary (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hA : 1 ≤ A)
    (hy : ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j)) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ j : ℕ, ∀ x : Site,
      radius x ≤ 6*2^j → c * boxDensity ν (2^j) ≤ twoPoint ν x := by
  obtain ⟨η,D,_,hη,_,hD,_,hg,_⟩ :=
    both_of_charge_history hν hδ hA (Filter.Eventually.of_forall hy)
  obtain ⟨c,hc,hl⟩ := density_lower hν (by linarith only [hη] : (1:ℝ) ≤ 3/2+η) hD hg 18
  refine ⟨min c 1,lt_min hc zero_lt_one,min_le_right ..,fun j x hx => ?_⟩
  have ht := Charge.Cube.l1_le (radius_le.mp hx)
  have hs : 1 ≤ (2:ℕ)^j := one_le_pow₀ one_le_two
  refine (mul_le_mul_of_nonneg_right (min_le_left ..) (boxDensity_pos hν hs).le).trans
    ((hl _ hs).trans (Charge.twoPoint_axis_le hν ?_))
  omega

theorem choose_offset (hc : 0 < c) (L : ℝ) (k : ℕ) :
    ∃ n : ℕ, 2 ≤ n ∧ L * loss (k+1) * slidingConstant ≤ c * (2:ℝ)^(n+k) := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt
    (L * loss (k+1) * slidingConstant / c) (by norm_num : (1:ℝ) < 2)
  exact ⟨m+2,by omega,(div_le_iff₀' hc).mp (hm.le.trans
    (pow_le_pow_right₀ one_le_two (by omega)))⟩

theorem dipole_lower (hν : IsFreeBoundaryState betaChi ν) (hL : 1 ≤ L)
    (hl : ∀ j : ℕ, ∀ x : Site,
      radius x ≤ 6*2^j → c * boxDensity ν (2^j) ≤ twoPoint ν x)
    {k n : ℕ} (hn : L * loss (k+1) * slidingConstant ≤ c * (2:ℝ)^(n+k))
    (i : ℕ) (hh : 0 < h) :
    L * (loss (k+1) * boxDensity ν (2^(i+n+k))) ≤ twoPoint (state h) (axis (2^i)) := by
  have hd := density_upper hν (one_le_pow₀ one_le_two : 1 ≤ (2:ℕ)^i)
    (Nat.pow_le_pow_right (by decide) (by omega : i ≤ i+n+k))
  have hr : (↑((2:ℕ)^i):ℝ) / ↑((2:ℕ)^(i+n+k)) = 1 / (2:ℝ)^(n+k) := by
    rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_two,add_assoc i n k,pow_add]
    field_simp
  rw [hr] at hd
  have hp := loss_pos (k+1)
  have hL' := zero_lt_one.trans_le hL
  have hv := boxDensity_pos hν (show 0 < (2:ℕ)^i by positivity)
  refine le_trans ?_ ((hl i (axis (2^i)) (by
    rw [StatisticalMechanics.PhaseDiagram.Decay.Growth.radius_axis]; omega)).trans (free_le_field hν hh _))
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_left hd (mul_pos hL' hp).le).trans ?_
  rw [← mul_assoc,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hv.le
  rwa [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Table
end
