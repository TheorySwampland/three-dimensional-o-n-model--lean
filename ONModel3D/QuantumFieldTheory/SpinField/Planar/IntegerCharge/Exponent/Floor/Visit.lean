module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Window.Induction
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Mirror.Square
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Visit
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.TripodBound

/-! The shorter displacement sets the dyadic scale in the near-leg
bound. The other input to that bound is the magnetic density at the
distance of the specified endpoint, even if this distance is shorter. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor

open NonGaussian Scaling Scaling.Collision
open Threshold (axial axial_pos)
open Charge.Tail (radius)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ p : ℝ}

private theorem scale_decay (hp : 0 ≤ p) {i : ℕ} {x : Site} (hx : ‖x‖ < (2:ℝ)^(i+1)) :
    ((2:ℝ)^i)^(-p) ≤ (3:ℝ)^p * decay p x := by
  have hr : (1 + ‖x‖) / 3 ≤ (2:ℝ)^i := by
    rw [pow_succ] at hx
    linarith only [hx, show (1:ℝ) ≤ 2^i from one_le_pow₀ one_le_two]
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) hr (neg_nonpos.mpr hp)).trans_eq ?_
  rw [Real.div_rpow (by positivity) (by positivity),
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3), div_inv_eq_mul, mul_comm, decay]

private theorem scale_cloud (hp : 0 ≤ p) {a b y : Site} (ha : a ≠ y) (hb : b ≠ y) :
    ∃ i : ℕ, (2:ℝ)^i ≤ ‖a-y‖ ∧ (2:ℝ)^i ≤ ‖b-y‖ ∧
      ((2:ℝ)^i)^(-p) ≤ (3:ℝ)^p * cloud p a b y := by
  have hm := le_min (Bridge.Chain.Local.site_one (sub_ne_zero.mpr ha))
    (Bridge.Chain.Local.site_one (sub_ne_zero.mpr hb))
  obtain ⟨i,hi,hu⟩ := exists_nat_pow_near hm one_lt_two
  refine ⟨i,hi.trans (min_le_left ..),hi.trans (min_le_right ..),?_⟩
  rcases min_lt_iff.mp hu with hu | hu
  · rw [norm_sub_rev] at hu
    exact (scale_decay hp hu).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (decay_pos p (y-b)).le) (by positivity))
  · rw [norm_sub_rev] at hu
    exact (scale_decay hp hu).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (decay_pos p (y-a)).le) (by positivity))

private theorem cancel (ν : State) (w : Site) :
    Bridge.fourPoint ν 0 0 0 w = twoPoint ν w := by
  rw [Threshold.twoPoint_eq, ← Bridge.Arm.visitMoment_zero]
  simp only [Bridge.Arm.visitMoment, Bridge.fourPoint, sq]

theorem point (h : Magnetic ν S z μ Δ) (hp : 3/2 < p) {C : ℝ} (hC : 0 < C)
    (hb : ∀ i : ℕ, NearLeg.width ν (11/4) i ≤ C * ((2:ℝ)^i)^(-p)) :
    ∃ K : ℝ, 0 < K ∧ ∀ j : ℕ, ∀ a b y : Site, (2:ℝ)^j ≤ 2*‖b-y‖ →
      Bridge.fourPoint ν y y a b ≤ K * axial ν (2^j) * cloud p a b y := by
  obtain ⟨D,hD,_,hd⟩ := axis h
  obtain ⟨Z,hZ,hz⟩ := NearLeg.control h.free (by norm_num : (0:ℝ) ≤ 11/4) (by norm_num)
  have hZ' := zero_lt_one.trans_le hZ
  have hf := NearLeg.factor_pos
  let K := max (NearLeg.factor * D) (Z * D * (C * 3^p))
  have hK : 0 < K := lt_of_lt_of_le (by positivity) (le_max_left ..)
  refine ⟨K,hK,fun j a b y hj => ?_⟩
  have hv : 0 < ‖b-y‖ := by linarith only [hj, show (0:ℝ) < 2^j by positivity]
  have hr : 0 < radius (b-y) := Nat.cast_pos (α := ℝ) |>.mp (by rwa [NearLeg.cast_radius])
  have hh := hd j (radius (b-y)) (by
    rw [← NearLeg.cast_radius (b-y)] at hj
    exact_mod_cast hj)
  have ha := axial_pos h.free (2^j)
  rw [NearLeg.Mirror.center h.free]
  by_cases he : a = y
  · subst a
    rw [sub_self,cancel]
    have hb' : 1 ≤ cloud p y b y := by
      have h0 : decay p (y-y) = 1 := by simp [decay]
      exact h0.ge.trans (le_add_of_nonneg_right (decay_pos p (y-b)).le)
    refine le_trans ?_ (le_mul_of_one_le_right (mul_pos hK ha).le hb')
    refine (NearLeg.point_near h.free hr (z := b-y)
      (by rw [NearLeg.cast_radius]; linarith only [hv])).trans ?_
    refine (mul_le_mul_of_nonneg_left hh hf.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left ..) ha.le
  obtain ⟨i,hi,hj',hu⟩ := scale_cloud (by linarith only [hp] : 0 ≤ p)
    he (sub_ne_zero.mp (norm_pos_iff.mp hv))
  have hw := (hb i).trans (mul_le_mul_of_nonneg_left hu hC.le)
  have hv' := cloud_pos p a b y
  calc
    _ ≤ Z * (D * axial ν (2^j)) * (C * (3^p * cloud p a b y)) :=
      (hz i _ _ hi hj').trans (mul_le_mul (mul_le_mul_of_nonneg_left hh hZ'.le)
        hw (NearLeg.width_pos h.free _ _).le (by positivity))
    _ = Z * D * (C * 3^p) * axial ν (2^j) * cloud p a b y := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right ..) ha.le) hv'.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor
