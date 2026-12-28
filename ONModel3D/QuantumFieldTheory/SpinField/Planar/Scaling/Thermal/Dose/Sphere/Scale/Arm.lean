module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Normalize
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Growth

/-! A cubic comparison suffices on each fixed layout. It
uses only the monotonicity of the box sum, before recovering
a thermal exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Scale

open Critical Filter MeasureTheory NonGaussian Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Visible
open Stress.Insertion.Radial (Word energy)
open Endpoint (raw centers steps steps_upper steps_limit steps_pos Represents Layout
  outerWidth grows mesh_limit outer pairing)
open NonGaussian.Threshold (boxDensity)
open Equator.Rigid (normalizedKernel)
open Uniqueness (Realizes)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {f : RealTest} {u : ℕ → ℕ} {Q : FieldLaw 2} {Δ t : ℝ}
    {m : ℕ} {y : Config 2 m} {hS : IsRawField S} {z : Spacing → Spacing}

def Controlled (z : Spacing → Spacing) : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ 1 → ∃ L > (0:ℝ), ∀ᶠ p in atTop,
    (z (inverseWidth p)).val * arm betaChi (box (steps t p - 1)) 0 ≤ L

theorem density (hν : IsFreeBoundaryState betaChi ν)
    {r n : ℕ} (hr : 0 < r) (hn : r ≤ n) :
    boxDensity ν r ≤ ((n:ℝ)/r)^3 * boxDensity ν n := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (hr.trans_le hn)
  rw [boxDensity,boxDensity,div_pow]
  refine (div_le_div_of_nonneg_right (Threshold.boxSum_mono hν hn) (by positivity)).trans_eq ?_
  field_simp

theorem arm_bound (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    {A : ℝ} (hA : 0 < A) (hd : ∀ p : ℕ+, boxDensity ν p.val ≤
      A * ((z (inverseWidth p)).val⁻¹)^2) : Controlled z := by
  intro t hp hu
  obtain ⟨C,hC,hcost⟩ := WallGate.cost_inner ht
  have ha := Shell.Arm.bound hν hC (eventually_atTop.mpr ⟨2,hcost⟩)
  let L := (2/t)^3 * A
  have hL : 0 < L := by unfold L; positivity
  refine ⟨32*C * Real.sqrt L,by positivity,?_⟩
  have hs := (tendsto_nat_floor_mul_atTop _ hp).comp
    (tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop)
  filter_upwards [hs.eventually ha,steps_pos hp,
    (steps_limit hp).eventually_const_le (half_lt_self hp)] with p hx hr hs'
  have hr' : (0:ℝ) < steps t p := Nat.cast_pos.mpr hr
  have hp' : (0:ℝ) < p.val := Nat.cast_pos.mpr p.pos
  have he : (p.val:ℝ)⁻¹ * (steps t p:ℝ) ≤ 1 := (steps_upper hp p).trans hu
  rw [inv_mul_le_iff₀ hp',mul_one] at he
  have hm : steps t p ≤ p.val := Nat.cast_le.mp he
  change t/2 ≤ (p.val:ℝ)⁻¹ * (steps t p:ℝ) at hs'
  rw [le_inv_mul_iff₀ hp'] at hs'
  have hratio : (p.val:ℝ) / steps t p ≤ 2 / t := by
    rw [div_le_div_iff₀ hr' hp]
    linarith only [hs']
  let b := (z (inverseWidth p)).val
  have hb : 0 < b := (z (inverseWidth p)).property
  have hD : boxDensity ν (steps t p) ≤ L * (b⁻¹)^2 := by
    refine (density hν hr hm).trans ((mul_le_mul (pow_le_pow_left₀ (by positivity) hratio 3)
      (hd p) (Threshold.boxDensity_pos hν p.pos).le (by positivity)).trans_eq ?_)
    rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_left hx hb.le).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hD) (by positivity : 0 ≤ 32*C)) hb.le).trans_eq ?_
  rw [Real.sqrt_mul hL.le,Real.sqrt_sq (inv_pos.mpr hb).le]
  field_simp

def calibrated (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (f : RealTest) (c : Spacing) (a : Spacing) : Spacing :=
  ⟨c.val * (probeUnit ν S f a).val,mul_pos c.property (probeUnit ν S f a).property⟩

theorem controlled (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (ht : Current.BoundedTwist) (c : Spacing) :
    Controlled (calibrated ν S f c) := by
  obtain ⟨A,hA,hd⟩ := Bond.density_probe hν hS hf
  refine arm_bound hν ht (mul_pos hA (sq_pos_of_pos c.property)) fun p => ?_
  have hh := (hd p.val p.pos).1
  rw [Bond.b,dite_eq_left p.pos] at hh
  refine hh.trans_eq ?_
  have hc : 0 < c.val := c.property
  change A * ((probeUnit ν S f (inverseWidth p)).val⁻¹)^2 = A * c.val^2 *
    ((c.val * (probeUnit ν S f (inverseWidth p)).val)⁻¹)^2
  rw [mul_inv,mul_pow]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Scale
end
