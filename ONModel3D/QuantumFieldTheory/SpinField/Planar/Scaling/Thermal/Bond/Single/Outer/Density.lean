module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer.Remote

/-! The exterior coefficient in the original window coordinates.
All magnetic weights cancel before taking the last limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open NonGaussian (betaChi)
open QFTInfra.CFT QFTInfra.Foundation Stress.Geometry
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ e a : ℝ} {A H : Infrared.Dipole}
    {hg : Dose.Leg.Geometry K Δ}
open Dose.Recovery (candidate)
open Equator.Law (dimension)
open Equator.Rigid (Measured Growth normalizedKernel)
open Bond.Stationary (spinLaw)
open Infrared Infrared.Correlation
open QFTInfra.Foundation Pulse


def anchor : Plane := fun _ => centerPoint

def place (s : Spacing) (u : Plane) := (16:ℝ) • (s.val • u - anchor)

theorem place_integral (s : Spacing) (F : Plane → ℝ) :
    (∫ u, (16 * s.val)^6 * F (place s u)) = ∫ u, F u := by
  let : Measure.IsAddHaarMeasure (volume : Measure Plane) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin 2 => (volume : Measure (Point 2)))
  have hd : Module.finrank ℝ Plane = 6 := by
    change Module.finrank ℝ (Fin 2 → Point 2) = 6
    rw [Module.finrank_pi_fintype]
    norm_num [Point]
  unfold place
  rw [integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume (fun u => F ((16:ℝ) • (u - anchor))) s.val
      (hR := s.property.le),hd,integral_sub_right_eq_self (fun u => F ((16:ℝ) • u)),
    Measure.integral_comp_smul_of_nonneg volume F (16:ℝ) (hR := by norm_num),hd]
  simp only [smul_eq_mul,mul_pow]
  have hs : 0 < s.val := s.property
  field_simp

theorem moved_leg (s : Spacing) (g : RealTest) (x : Point 2) :
    leg Δ ⟨16,by norm_num⟩ (pullback (leg Δ s g)) ((16:ℝ) • (s.val • x - centerPoint)) =
      (16*s.val)^(Δ-3) * g x := by
  change (16:ℝ)^(Δ-3) * (s.val^(Δ-3) *
    g (s.val⁻¹ • ((16:ℝ)⁻¹ • ((16:ℝ) • (s.val • x - centerPoint)) - -centerPoint))) = _
  rw [inv_smul_smul₀ (by norm_num : (16:ℝ) ≠ 0),sub_neg_eq_add,sub_add_cancel,inv_smul_smul₀ s.property.ne',
    Real.mul_rpow (by norm_num) s.property.le,mul_assoc]

theorem shifted_weight (X : Pulse) (s : Spacing) (u : Plane) :
    weight Δ e (magnify Δ e (X.scale Δ e s)).pair (place s u) =
      (16*s.val)^e / (16*s.val)^6 * weight Δ e X.pair u := by
  have hp : 0 < 16*s.val := mul_pos (by norm_num) s.property
  have hd : density (magnify Δ e (X.scale Δ e s)).pair (place s u) =
      (16*s.val)^(Δ-3) * X.pair.1 (u 0) * ((16*s.val)^(Δ-3) * X.pair.2 (u 1)) :=
    congrArg₂ (· * ·) (moved_leg s _ _) (moved_leg s _ _)
  have hr : radius (place s u 0 - place s u 1) = 16*s.val * radius (u 0 - u 1) := by
    simp only [place,Pi.smul_apply,Pi.sub_apply,anchor]
    rw [← smul_sub,sub_sub_sub_cancel_right,← smul_sub,smul_smul,radius_smul hp.le]
  rw [weight,hd,hr,Real.mul_rpow hp.le (show 0 ≤ radius (u 0 - u 1) from Real.sqrt_nonneg _),weight,density]
  rw [Real.rpow_sub hp,Real.rpow_sub hp,show (16*s.val)^(3:ℝ) = (16*s.val)^3 by norm_cast,
    two_mul,Real.rpow_add hp]
  have hh := Real.rpow_pos_of_pos hp Δ
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer
end
