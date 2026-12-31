module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Charge.Recover
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Whole.Round
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Split.Physical
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scale the constant spherical pressure derivative to the
latitude of a cap. The resulting formula also supplies the local
comparison density near the bridge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Charge

open Critical Filter MeasureTheory Real Set
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open Stress.Multiple.Expansion.Window (placeTest placeTest_compact)
open Density (place_apply)
open Strong (dilated)
open Loop.Source (strength)
open Inversion (denominator denominator_pos)
open Ward (atField)
open Polar (doubled)
open scoped Topology

variable {Q : FieldLaw 2} {c Δ s T U θ A p : ℝ}
    {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}
    {f : RealTest} {φ : Mean.Functional} {Y : Lp ℝ 2 Q.toMeasure}

def magnetic (Δ s p : ℝ) (x : Point 2) :=
  s^(-Δ) * Sphere.weight Δ (s⁻¹ • x) * p

theorem magnetic_cont (Δ s p : ℝ) : Continuous (magnetic Δ s p) := by
  have h : Continuous (fun x : Point 2 => s⁻¹ • x) := by fun_prop
  have h' := (Sphere.smooth_weight Δ).continuous.comp h
  exact (h'.const_mul (s^(-Δ))).mul_const p

theorem undo (hs : 0 < s) (Δ : ℝ) (f : RealTest) :
    placeTest Δ ⟨s,hs⟩ 0 (placeTest Δ ⟨s⁻¹,inv_pos.mpr hs⟩ 0 f) = f := by
  refine SchwartzMap.ext fun x => ?_
  rw [place_apply,place_apply,inv_inv,smul_inv_smul₀ hs.ne',inv_rpow hs.le,
    mul_inv_cancel_left₀ (rpow_pos_of_pos hs _).ne']

theorem mass (hs : 0 < s) (Δ p : ℝ) (f : RealTest) :
    (∫ x, placeTest Δ ⟨s⁻¹,inv_pos.mpr hs⟩ 0 f x * Sphere.weight Δ x) * p =
      ∫ x, f x * magnetic Δ s p x := by
  have h := Measure.integral_comp_inv_smul_of_nonneg volume
    (fun x : Point 2 => placeTest Δ ⟨s⁻¹,inv_pos.mpr hs⟩ 0 f x * Sphere.weight Δ x) hs.le
  have hd : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  rw [hd,smul_eq_mul] at h
  apply mul_left_cancel₀ (pow_ne_zero 3 hs.ne')
  rw [← mul_assoc,← h,← integral_mul_const,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [place_apply,inv_inv,smul_inv_smul₀ hs.ne',inv_rpow hs.le,← rpow_neg hs.le,
    neg_sub,rpow_sub hs,show s^(3:ℝ) = s^3 from rpow_natCast s 3]
  unfold magnetic
  rw [rpow_neg hs.le]
  ring

theorem scaled (hc : Stress.ConformalLaw (Q.map fun w => c • w) Δ)
    (hr : FirstZero.RegularLaw (Q.map fun w => c • w))
    (hz : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (hT : 0 ≤ T) (hs : 0 < s)
    (hy : Density.Bulk hu (dilated Δ s (fun x => T * Sphere.weight (3-Δ) x)) Y)
    (hf : Collision.Window f) :
    atField Y (reading hu f) =
      ∫ x, f x * magnetic Δ s (deriv (Sphere.free hu) T / (2*π^2)) x := by
  have h := Upper.spherical (3-Δ) hT
  have hx := Density.double hz hΔ h (fun x => by rw [Sphere.reflection_weight])
    (spherical_reads hu hΔ hT)
  let a := placeTest Δ ⟨s⁻¹,inv_pos.mpr hs⟩ 0 f
  have ha : Collision.Window a := by
    refine ⟨placeTest_compact _ _ _ hf.1,fun x => ?_⟩
    unfold a
    rw [place_apply]
    exact mul_nonneg (rpow_pos_of_pos (inv_pos.mpr hs) _).le (hf.2 _)
  have he := Density.placed_mean hc hs hΔ hT (contDiff_const.mul (Sphere.smooth_weight _))
    h hx hy ha.1
  unfold a at he
  rw [undo] at he
  rw [← he,Mean.scalar hu hr hΔ hz hc T ha,Response.slope,mass hs]

theorem eval_scaled (hc : Stress.ConformalLaw (Q.map fun w => c • w) Δ)
    (hr : FirstZero.RegularLaw (Q.map fun w => c • w))
    (hz : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (hT : 0 ≤ T) (hs : 0 < s)
    (hy : Density.Bulk hu (dilated Δ s (fun x => T * Sphere.weight (3-Δ) x)) Y)
    (hφ : Mean.Law hu Y φ) {F : Point 2 → ℝ} (hi : Integrable F) :
    Mean.eval φ F = ∫ x, F x * magnetic Δ s (deriv (Sphere.free hu) T / (2*π^2)) x := by
  refine recover (magnetic_cont _ _ _) (fun ε hε x => ?_) hi
  rw [Mean.profile_read hφ hε]
  exact scaled hc hr hz hΔ hT hs hy (Mean.sample_window hε x)

theorem magnetic_cap (hθ : θ ∈ Ioo 0 π) (Δ p : ℝ) (x : Point 2) :
    magnetic Δ (tan (θ/2))⁻¹ p x =
      sin θ ^ Δ * Sphere.weight Δ x * cap Δ (cos θ) (axis x) * p := by
  have hs := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have ht := tan_pos_of_pos_of_lt_pi_div_two (half_pos hθ.1) (by linarith only [hθ.2])
  have hk : 0 < 1+cos θ * axis x := by
    apply pos_of_mul_pos_right _ (denominator_pos x).le
    rw [scale_denominator hθ]
    exact mul_pos hs (mul_pos (inv_pos.mpr ht) (denominator_pos _))
  rw [magnetic,inv_inv,cap]
  change (tan (θ/2))⁻¹^(-Δ) * denominator (tan (θ/2) • x)^(-Δ) * p =
    sin θ ^ Δ * denominator x ^ (-Δ) * (1+cos θ * axis x)^(-Δ) * p
  rw [← mul_rpow (inv_pos.mpr ht).le (denominator_pos _).le,
    mul_assoc (sin θ ^ Δ),← mul_rpow (denominator_pos x).le hk.le,scale_denominator hθ,
    mul_rpow hs.le (mul_pos (inv_pos.mpr ht) (denominator_pos _)).le,
    rpow_neg hs.le,mul_inv_cancel_left₀ (rpow_pos_of_pos hs _).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Charge
end
