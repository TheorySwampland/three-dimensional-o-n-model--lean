module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Return
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main

/-! A common root comparison for the magnetic and thermal predictions.
Only the recovered bond and the critical twist bound enter the power
estimate. No charge-two box-to-axis hypothesis is needed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Filter MeasureTheory NonGaussian
open NonGaussian.Threshold (boxDensity boxDensity_pos)
open Dose.Cumulant (mark)
open Dose.Transport

variable {ν : State} {S : LatticeFamily} {f : RealTest} {hS : IsRawField S}

/-- The probe variance and the sharp-box density are comparable at
every positive radius, including radii before the probe is calibrated. -/
theorem density_probe (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) :
    ∃ A > (0 : ℝ), ∀ r : ℕ, 0 < r →
      boxDensity ν r ≤ A * b ν S f r ^ 2 ∧ b ν S f r ^ 2 ≤ A * boxDensity ν r := by
  let Y := fun n => max (boxDensity ν n / b ν S f n ^ 2)
    (b ν S f n ^ 2 / boxDensity ν n)
  obtain ⟨l,u,hl,hu,h⟩ := Equator.Rigid.calibration hν hS hf
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (h (fun i => i+1) Nat.succ_pos (tendsto_add_atTop_nat 1))
  obtain ⟨D,hD⟩ := ((Set.finite_Iic N).image Y).bddAbove
  let A := max (max u l⁻¹) D
  refine ⟨A,hu.trans_le ((le_max_left ..).trans (le_max_left ..)),fun r hr => ?_⟩
  suffices Y r ≤ A by
    exact ⟨(div_le_iff₀ (sq_pos_of_pos (b_pos ν S f r))).mp (le_max_left .. |>.trans this),
      (div_le_iff₀ (boxDensity_pos hν hr)).mp (le_max_right .. |>.trans this)⟩
  rcases le_or_gt r N with hn | hn
  · exact (hD (show Y r ∈ Y '' Set.Iic N from ⟨r,hn,rfl⟩)).trans (le_max_right ..)
  obtain _ | r := r
  · omega
  have he : boxDensity ν (r+1) / b ν S f (r+1) ^ 2 =
      Equator.Rigid.factor ν S f (r+1) hr * boxDensity ν (r+1) := by
    rw [b,dite_eq_left hr,inv_pow,div_inv_eq_mul,mul_comm]
    rfl
  obtain ⟨h₁,h₂⟩ := hN r (by omega)
  apply le_trans _ (show max u l⁻¹ ≤ A from le_max_left ..)
  unfold Y
  rw [← inv_div (boxDensity ν (r+1)) (b ν S f (r+1) ^ 2), he]
  exact max_le_max h₂ (by simpa only [one_div] using one_div_le_one_div_of_le hl h₁)

private theorem heat_ratio {c d : ℝ} {r R : ℕ} (hν : IsFreeBoundaryState betaChi ν)
    (hr : 0 < r) (hR : r ≤ R) (hc : 0 < c) (hd : d ≤ 11 / 4)
    (hp : c * ((r : ℝ) / R)^d * Unit.p ν r ≤ Unit.p ν R) :
    Unit.p ν r / Unit.p ν R ≤ c⁻¹ * mark R (11/4) r := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have h₁ := (one_le_div hr').mpr (Nat.cast_le.mpr hR)
  rw [mark_rpow hr hR,le_inv_mul_iff₀ hc,← mul_div_assoc,div_le_iff₀ (Unit.p_pos hν _)]
  rw [show (r:ℝ) / R = ((R:ℝ) / r)⁻¹ by rw [inv_div], Real.inv_rpow (by positivity),
    mul_right_comm, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hp
  rw [mul_comm _ (Unit.p ν R)]
  exact hp.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le h₁ hd) (Unit.p_nonneg ν R))

/-- The strict relative power controls the square of the magnetic
probe directly by the heat ratio, uniformly over all earlier scales. -/
theorem Recovers.density_heat (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (ht : Current.BoundedTwist) :
    ∃ H > (0 : ℝ), ∀ r R : ℕ, 0 < r → r ≤ R →
      boxDensity ν r / boxDensity ν R ≤ H * (Unit.p ν r / Unit.p ν R) := by
  obtain ⟨A,hA,ha⟩ := density_probe hν hS hf
  obtain ⟨η,c,_,hη,_,hc,_,hp⟩ := h.power_of_twist hν hf ht
  refine ⟨A^2 * c⁻¹,by positivity,fun r R hr hR => ?_⟩
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hv := Real.one_le_rpow ((one_le_div hr').mpr (Nat.cast_le.mpr hR)) hη.le
  rw [mul_assoc]
  refine le_trans (b := A^2 * (b ν S f r / b ν S f R)^2) ?_ ?_
  · rw [div_pow,← mul_div_assoc,div_le_div_iff₀ (boxDensity_pos hν (hr.trans_le hR))
      (sq_pos_of_pos (b_pos ν S f _))]
    exact (mul_le_mul (ha r hr).1 (ha R (hr.trans_le hR)).2
      (sq_nonneg _) (mul_nonneg hA.le (sq_nonneg _))).trans_eq (by ring)
  · apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [le_inv_mul_iff₀ hc]
    exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc.le hv) (sq_nonneg _)).trans
      (hp r R hr hR).1

theorem Recovers.control (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (ht : Current.BoundedTwist) :
    ∃ W, Dose.Transport.Control ν (11/4) W := by
  obtain ⟨d,c,_,hd,hc,hp⟩ := (h.onClusters hν hf).lower_power hν hS hf (fun _ he => he.2)
  obtain ⟨H,hH,hh⟩ := h.density_heat hν hf ht
  have hu := fun r R hr hR => heat_ratio hν hr hR hc hd.le (hp r R hr hR)
  refine ⟨max 1 (max c⁻¹ (H*c⁻¹)),le_max_left ..,?_,?_⟩
  · intro r R hr hR
    rw [← div_le_iff₀ (Unit.p_pos hν _)]
    exact (hu r R hr hR).trans (mul_le_mul_of_nonneg_right
      ((le_max_left ..).trans (le_max_right ..)) (Real.exp_pos _).le)
  · intro r R hr hR
    rw [← div_le_iff₀ (boxDensity_pos hν (hr.trans_le hR))]
    refine ((hh r R hr hR).trans (mul_le_mul_of_nonneg_left (hu r R hr hR) hH.le)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((le_max_right ..).trans (le_max_right ..)) (Real.exp_pos _).le

theorem Recovers.local_prediction {k₀ : ℕ} {C : ℝ}
    (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (ht : Current.BoundedTwist) (hC : 0 < C) (hflow : Dose.Transport.Flow ν k₀ C)
    (M K : ℕ) (hK : 1 ≤ K) :
    ∃ k > 0, ∃ H ≥ (0 : ℝ), ∀ᶠ R in atTop,
      Dose.Prediction.Local ν (Unit.T ν) M R K k (11/4) H := by
  obtain ⟨_,hW⟩ := h.control hν hf ht
  obtain ⟨V,hV,hv⟩ := Stress.Fixed.Construction.WallGate.cost_inner ht
  exact Dose.Transport.local_bound hν hS hf (h.onClusters hν hf) (fun _ he => he.2)
    hW hV (eventually_atTop.mpr ⟨2,hv⟩) hC hflow M K hK

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
