module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery.Candidate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation.Heated
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Match the centered thermal level on the spin row to the exponent
of the actual magnetic law by testing the lowest spectral band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open NonGaussian (betaChi)
open QFTInfra.CFT QFTInfra.Foundation Stress.Geometry
open scoped Topology InnerProductSpace

variable {ν : Collision.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {u : ℕ → ℕ} {Δ e a : ℝ}
open Dose.Recovery (candidate)
open Equator.Law (dimension)
open Equator.Rigid (Measured Growth normalizedKernel)
open Bond.Stationary (spinLaw)
open Infrared Infrared.Correlation

open Stress.Insertion.Radial
open Dose.Neutral.Dipole (Profile base shot_axis unitAxis)

theorem bottom_eq {K : Kernel 2} (h : Dose.Leg.Geometry K Δ)
    {x : Dose.Leg.Magnetic K Δ} (hx : Profile K Δ e x)
    (hh : Channel.Floor K Δ (Channel.bottom K Δ)) : Channel.bottom K Δ = e := by
  refine le_antisymm (le_of_not_gt fun he => ?_) (le_csSup ?_ ?_)
  · have hv := hh (1/2) (by norm_num) (by norm_num) e he
    rw [shot_axis (by norm_num) (by norm_num)] at hv
    exact hx.positive.ne' ((real_inner_comm _ _).trans (hv _ hx.eigen.band))
  · exact ⟨_,fun _ hl => le_of_not_gt fun he => by
      have hv := hl (1/2) (by norm_num) (by norm_num) e he
      rw [shot_axis (by norm_num) (by norm_num)] at hv
      exact hx.positive.ne' ((real_inner_comm _ _).trans (hv _ hx.eigen.band))⟩
  exact fun _ ht hu _ hp => hx.cutoff h ht hu hp

theorem level (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hw : Measured ν S f) (h : Uniqueness.Realizes ν S f u Q)
    (hg : Dose.Leg.Geometry (normalizedKernel Q) (dimension f Q)) :
    ∃ a : ℝ, Level hg (candidate f Q) a := by
  obtain ⟨_,hs,hc⟩ := hw.primary hν hS hf h.cluster
  obtain ⟨_,hg'⟩ := Growth.of_twist hν Current.bounded_twist
  obtain ⟨hl,hu,hp,_⟩ := hg'.calibrated hν hS hf h.cluster hs
  obtain ⟨_,r,hr,hy,_⟩ := Dose.Recovery.spectral hν hS hf hw h.cluster
  rw [hr] at hy
  have hP : spinLaw Q ∈ Reheat.family S := ⟨_,_,_,Bond.Stationary.row hν hS hf h hp⟩
  have ht := Bond.Stationary.spin_scales hp hs
  have hk := Bond.Stationary.kernel hν hS hf h.cluster hp
  have hc' := Equator.Rigid.normalized_conformal hc
  have hlow : 1/2 < dimension f Q := by linarith only [hl,hg'.gap]
  have hhigh : dimension f Q ≤ 3/4 := by linarith only [hu,hg'.gap]
  rw [← hk] at hc' hy
  suffices ∀ g : Dose.Leg.Geometry (Reheat.componentKernel (spinLaw Q)) (dimension f Q),
      ∃ a : ℝ, Level g (candidate f Q) a by
    rw [hk] at this
    exact this hg
  intro g
  obtain ⟨_,hx⟩ := hy
  have he := bottom_eq g hx (Channel.automatic hS hP ht hlow.le hc').sup
  rw [← he]
  exact heated hS hP ht hlow hhigh hc' g

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer
end
