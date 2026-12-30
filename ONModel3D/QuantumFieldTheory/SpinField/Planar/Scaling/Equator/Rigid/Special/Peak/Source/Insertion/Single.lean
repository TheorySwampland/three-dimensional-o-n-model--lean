module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Endpoint
import Mathlib.Tactic.Ring

/-! A single insertion responds through an ordinary signed
density and one point mass. The source perturbation can vary
freely at the marked point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame)
open scoped Topology

open Critical NonGaussian Stress.Fixed

def singleDensity (F : Frame) (u : ℝ) (z : Site) (f ω : Point 2 → ℝ) (x : Point 2) :=
  drive F f ω x * cov F f (F.insert u z f ω) (F.point x) -
    innerDensity F u z f ω (F.mean f) x

def singleMass (F : Frame) (u : ℝ) (z : Site) (f ω : Point 2 → ℝ) :=
  -endpoint F u z f ω (F.mean f)

variable {F : Frame} {f W ω b : Point 2 → ℝ}

theorem Density.tested {L : Observable → ℝ} (hd : Density F (driveTest F f ω b) L) :
    Integrable (fun x => b x * (drive F f ω x * L (F.point x))) ∧
      L (F.field (driveTest F f ω b)) = ∫ x, b x * (drive F f ω x * L (F.point x)) := by
  have he : (fun x => driveTest F f ω b x * L (F.point x)) =
      (fun x => b x * (drive F f ω x * L (F.point x))) := by
    funext x
    simp only [driveTest, Pi.mul_apply]
    ring
  exact ⟨he ▸ hd.integrable, by rw [hd.value, he]⟩

variable (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A)
    (hW : Continuous W) (hK : HasCompactSupport W) (ho : Continuous ω) (hb : Continuous b)

include hν hW hK ho hb in
theorem drive_integrable : Integrable (driveTest F (F.source W ω) ω b) := by
  simpa only [zero_smul, add_zero] using (source_curve hν hW hK ho hb).integrated 0 |>.2

include hν hρ hA hW hK ho hb

theorem leg_test {L : Observable → ℝ} (h : Test F L) (u : ℝ) (z : Site) :
    let f := F.source W ω
    Integrable (fun x => b x * innerDensity F u z f ω L x) ∧
    L (leg F u z f ω b) =
      -(∫ x, b x * innerDensity F u z f ω L x) - b (F.position z) * endpoint F u z f ω L := by
  have hc := source_curve hν hW hK ho hb
  have hg := removed_curve F hc u z
  refine h.leg_density hρ ?_ ?_ ?_
  · simpa only [zero_smul, add_zero] using (bulk_tangent hρ hA hc u z).bounded.1
  · simpa only [zero_smul, add_zero] using (hg.continuous_slope 0).measurable
  · simpa only [zero_smul, add_zero] using (hg.integrated 0).2

theorem single_distribution (u : ℝ) (z : Site) :
    let f := F.source W ω
    Integrable (fun x => b x * singleDensity F u z f ω x) ∧
    HasDerivAt (fun r : ℝ => F.one u z (F.source W (ω + r • b)) (ω + r • b))
      ((∫ x, b x * singleDensity F u z f ω x) + b (F.position z) * singleMass F u z f ω) 0 := by
  intro f
  obtain ⟨hw, hx, _⟩ := source_bounds hν hρ hA hW hK ho hb u z
  obtain ⟨hi, he⟩ := (Density.covariance hρ (drive_integrable hν hW hK ho hb) hw hx).tested
  obtain ⟨hi', he'⟩ := leg_test hν hρ hA hW hK ho hb (Test.average hρ hw) u z
  constructor
  · simpa only [singleDensity, mul_sub, f] using hi.sub' hi'
  · refine (one_derivative hν hρ hA hW hK ho hb u z).congr_deriv ?_
    rw [he, he']
    simp only [singleDensity, mul_sub, f, integral_sub hi hi', singleMass]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion
end
