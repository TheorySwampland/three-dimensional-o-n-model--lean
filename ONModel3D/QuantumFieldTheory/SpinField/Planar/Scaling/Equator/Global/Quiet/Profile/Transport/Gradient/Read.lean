module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Gradient.Fraction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact spin probes for a derivative of the smoothed
magnetic point, at arbitrary off-grid positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Gradient

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics Real Set
open Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Selection.Speed (spacing)
open OrderedPhase.Wick (axisDerivative)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative tsupport_axisDerivative_subset)
open Insertion (Frame kernel kernel_smooth kernel_compact kernel_zero PositiveSource Pricing expense)
open scoped Topology ContDiff

variable {F : Frame} {ρ B C K : ℝ} {x y : Point 2} {i : Fin 3}
    {z : Site} {D : Finset Site}

open Selection.Observation.Estimate.Single (spin)

theorem derivative_sum (hρ : 0 < F.ρ) (hd : F.Covers x D) (i : Fin 3)
    (σ : SpinConfiguration 2) :
    derivative F x i σ =
      ∑ z ∈ D, fraction F x i z * ((σ z).val 0 / amp F.ν F.t) := by
  rw [← fraction_expand hρ hd i (fun z => (σ z).val 0 / amp F.ν F.t),
    derivative_sensor hρ,Pi.smul_apply,smul_eq_mul,sensor,← integral_const_mul,
    ← integral_sub_left_eq_self (fun y => partialKernel F.ρ i y *
      ((σ (Collision.cell (spacing F.t) (x-y))).val 0 / amp F.ν F.t)) volume x]
  apply integral_congr_ae
  filter_upwards with y
  simp only [sub_sub_cancel]
  change _ = partialKernel F.ρ i (x-y) * (sampledSpin (spacing F.t) 0 σ y / amp F.ν F.t)
  ring

theorem shifted (hρ : 0 < F.ρ) (x : Point 2) (i : Fin 3) (z : Site) :
    shift z (derivative F x i) = derivative F (x + F.position z) i := by
  funext σ
  let τ := QFTInfra.Lattice.MaximalCorrelation.translate z σ
  have hd := (Frame.point_smooth hρ σ).differentiable (by simp) (x + F.position z)
  have ht := hd.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).add_const (F.position z))
  have he : (fun y => F.point y τ) = (fun y => F.point (y + F.position z) σ) :=
    funext fun y => by rw [Frame.point_shift]; rfl
  change fderiv ℝ (fun y => F.point y τ) x (Pi.single i 1) = _
  rw [he]
  erw [ht.fderiv]
  rfl

def site (F : Frame) (x : Point 2) (i : Fin 3) (z : Site) :=
  F.ρ^4 * fraction F x i z / amp F.ν F.t

theorem site_le (hρ : 0 < F.ρ) (x : Point 2) (i : Fin 3) (z : Site) :
    |site F x i z| ≤ size i * F.cellUnit := by
  rw [site,abs_div,abs_mul,abs_of_pos (pow_pos hρ 4),abs_of_pos (amp_pos ..),
    Frame.cellUnit,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (fraction_le hρ _ _ _) (amp_pos ..).le

theorem probe_eq (hρ : 0 < F.ρ) (hd : F.Covers x D) (i : Fin 3) :
    Price.probe D (site F x i) = F.ρ^4 • derivative F x i := by
  funext σ
  rw [Price.probe,Pi.smul_apply,smul_eq_mul,derivative_sum hρ hd,Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by rw [site]; ring

theorem point_shift (z : Site) (σ : SpinConfiguration 2) :
    shift z (spin 0) σ = (σ z).val 0 := by
  change (σ (z+0)).val 0 = _
  rw [add_zero]

theorem difference_sum (hρ : 0 < F.ρ) (hd : F.Covers x D) (i : Fin 3) :
    derivative F x i = (amp F.ν F.t)⁻¹ •
      ∑ z ∈ D, fraction F x i z • (shift z (spin 0)-spin 0) := by
  simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,fraction_mass hρ hd,
    zero_smul,sub_zero]
  funext σ
  rw [derivative_sum hρ hd,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Pi.smul_apply,smul_eq_mul,point_shift]
  ring

theorem bounded (hρ : 0 < F.ρ) (hd : F.Covers x D) (i : Fin 3) :
    IsBoundedObservable (derivative F x i) := by
  have hs : IsBoundedObservable (spin 0) := coordinate_bounded 0 0
  rw [difference_sum hρ hd]
  exact (IsBoundedObservable.finsetSum _ (fun z =>
    ((hs.translate z).sub hs).smul (fraction F x i z)) _).smul _

theorem support (hρ : 0 < F.ρ) (hd : F.Covers x D) (i : Fin 3) :
    DependsOn (derivative F x i) (D : Set Site) := by
  intro σ τ e
  rw [derivative_sum hρ hd,derivative_sum hρ hd]
  exact Finset.sum_congr rfl fun z hz => by rw [e z hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Gradient
end
