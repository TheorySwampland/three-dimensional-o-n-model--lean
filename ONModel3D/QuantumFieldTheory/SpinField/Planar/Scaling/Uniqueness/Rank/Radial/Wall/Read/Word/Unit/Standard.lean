module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Unit.Face
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Expose
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Spectral data for the component-normalized limit at the critical
temperature. The endpoint and the two-leg bottom are computed from
the same magnetic law before using any bond normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial hiding step
open Thermal.Infrared hiding sample
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Dipole (vacuum base)
open Thermal.Dose.Neutral.Fourier (Label)
open NonGaussian.Pairing (WordBound)
open Thermal.Crossing (Spectrum)
open Stress.Fusion.Odd (Full)
open Channel (ground)
open Wedge
open Thermal.Bond.Single
open Stress.Multiple.Expansion.Window
open Thermal.Infrared.Correlation (Plane density density_eq Active)
open Equator.Rigid (normalizedKernel normalizedLaw line)
open QFTInfra.Foundation (Point)
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {μ : Spectrum} {K : Kernel 2} {Δ d e J p : ℝ}
  {x y : Magnetic K Δ} {t : ℕ → ℝ} {u : ℕ → Magnetic K Δ} {h : Geometry K Δ}

open Stress.Shear.Net.Window (Atom placed radial radial_eq empty_radial)
open Equator.Rigid (Measured)
open Equator.Law (dimension)
open NonGaussian (betaChi)
open NonGaussian.Pairing (integrableWords_of_limit)
open Planar.Recovery.Layer.Match.Sphere (Positive)
variable {ν : Thermal.Bond.State} {S : LatticeFamily} {f : RealTest} {u : ℕ → ℕ}
    {ρ : ℝ} {v : Thermal.Bond.Magnetic Q} {V : space Q Δ}
    {H : Thermal.Infrared.Dipole} {s : Spacing}

open Thermal.Dose.Recovery (candidate)
open Equator.Rigid (Growth normalized_regular)
open Outer (calibratedPulse seed seed_windows seed_support)
open Thermal.Bond (Invariant invariant motion probe direction)
open Barrier.Compact (StrongOn from_strong)

namespace Unit

open Thermal.Bond.Stationary (spinLaw)

theorem standard (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) (h : Realizes ν S f u Q) :
    let K := normalizedKernel Q
    let Δ := dimension f Q
    let e := candidate f Q
    1 ≤ e ∧ e < 11/4 ∧ Channel.Floor K Δ e ∧
      Spin.Sector (Thermal.Infrared.Pair.centered K Δ) ∧ Full K Δ ∧
      FiniteDimensional ℝ (Band (magneticExtension K) Δ (Δ+1)) ∧
      ∃ μ, ∃ r : Thermal.Bond.Radial (spinLaw Q) Δ μ, r.K = K ∧
        WordBound (spinLaw Q) ∧ OrthogonalLaw ((spinLaw Q).map (fun ω => r.unit.val • ω)) := by
  dsimp only
  obtain ⟨_,hs,hc⟩ := hw.primary hν hS hf h.cluster
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  obtain ⟨hl,hu,ha,_⟩ := hg.calibrated hν hS hf h.cluster hs
  obtain ⟨_,r,hr,hx,h₁,h₂⟩ := Thermal.Dose.Recovery.spectral hν hS hf hw h.cluster
  rw [hr] at hx
  have hP : spinLaw Q ∈ Thermal.Reheat.family S :=
    ⟨_,_,_,Thermal.Bond.Stationary.row hν hS hf h ha⟩
  have ht := Thermal.Bond.Stationary.spin_scales ha hs
  have hk := Thermal.Bond.Stationary.kernel hν hS hf h.cluster ha
  have hc' := Equator.Rigid.normalized_conformal hc
  have hlow : 1/2 < dimension f Q := by linarith only [hl,hg.gap]
  have hhigh : dimension f Q ≤ 3/4 := by linarith only [hu,hg.gap]
  obtain ⟨_,he,_,hc₀,_,_,hb⟩ := Thermal.Length.Remote.growth Current.bounded_twist
  have hgeom := (Thermal.Dose.Sphere.Scale.measured hν hS hf hw h.cluster).1
  rw [← hk] at hgeom hc' hx ⊢
  obtain ⟨_,hx⟩ := hx
  have hfloor := (Channel.automatic hS hP ht hlow.le hc').sup
  have he' := Outer.bottom_eq hgeom hx hfloor
  rw [he'] at hfloor
  exact ⟨by linarith only [h₁,hlow],by linarith only [h₂.trans_le (min_le_right _ _)],
    hfloor,Thermal.Infrared.Pair.heated hS hP ht hlow.le hc',
    Transit.full hb he hc₀ hS hP ht hlow hhigh hc',
    Thermal.Infrared.Wall.finite hS hP ht hlow.le hc' _,
    Wedge.Kernel.realization hS hP ht hlow hhigh hc'⟩

end Unit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
end
