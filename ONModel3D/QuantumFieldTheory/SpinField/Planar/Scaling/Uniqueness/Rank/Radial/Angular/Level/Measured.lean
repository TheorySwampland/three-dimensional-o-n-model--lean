module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Level.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Unit.Standard

/-! On every actual magnetic cluster law the angular cone alone
suffices for simplicity. The spectral data and magnetic normalization
are those of the same lattice realization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

open Thermal.Dose.Leg.Insert (neutral)
open Thermal.Dose.Neutral.Dipole (vacuum flow_vacuum)
open Thermal.Infrared
open Stress.Fusion.Odd
open Stress.Insertion

namespace Level

variable {d e t : ℝ} {x y : Magnetic K Δ}

open Thermal.Dose.Neutral (Acute Dual)
open Thermal.Dose.Neutral.Fourier (Label Cut)
open Double (wedge both skew)
variable {C : ProperCone ℝ (Copies K Δ)} {p : Profile K Δ} {hu : Δ ≤ 3/4}

open NonGaussian (betaChi)
open Thermal.Dose.Neutral.Dipole (base vacuum_unit)
open Thermal.Crossing (Spectrum)
open Equator.Rigid (Measured normalizedKernel)
open Equator.Law (dimension)
open Thermal.Dose.Recovery (candidate)

variable {ν : Thermal.Bond.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}

private theorem on_kernel (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) (hc : Preserved p hu C)
    (hs : Seeded C) (ha : Acute C)
    (hr : ∃ μ : Spectrum, ∃ r : Thermal.Bond.Radial Q Δ μ, r.K = K)
    (hfloor : Channel.Floor K Δ e)
    (hspin : Thermal.Infrared.Spin.Sector (Thermal.Infrared.Pair.centered K Δ))
    (hfull : Full K Δ)
    (hb : FiniteDimensional ℝ (Band (magneticExtension K) Δ (Δ+1)))
    (hE : FiniteDimensional ℝ (Band (magneticExtension K) Δ e))
    (he : 1 ≤ e) (he' : e < 3) :
    Module.finrank ℝ (front K Δ e) ≤ 1 := by
  obtain ⟨_,r,rfl⟩ := hr
  have hd := hc.minimum hs ha (vacuum_unit r p.geometry)
    (zero_le_one.trans he) hfloor hE
  have : FiniteDimensional ℝ (front r.K Δ e) :=
    Submodule.finiteDimensional_of_le
      (show front r.K Δ e ≤ Band (magneticExtension r.K) Δ e from inf_le_right)
  exact rank hν hS hf hQ r hd hc hs ha hfloor hspin hfull hb he he'

theorem measured (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) (hQ : Q ∈ clusterLaws ν S f)
    {D : ProperCone ℝ (Copies (normalizedKernel Q) (dimension f Q))}
    {r : Profile (normalizedKernel Q) (dimension f Q)} {hh : dimension f Q ≤ 3/4}
    (hc : Preserved r hh D) (hs : Seeded D) (ha : Acute D) :
    Module.finrank ℝ (front (normalizedKernel Q) (dimension f Q) (candidate f Q)) ≤ 1 := by
  obtain ⟨_,h⟩ := (realizes_iff hν hS hf).mp hQ
  obtain ⟨he,he',hfloor,hspin,hfull,hb,_⟩ :=
    Wall.Read.Word.Unit.standard hν hS hf hw h
  obtain ⟨μ,R,hR,_⟩ := Thermal.Dose.Recovery.spectral hν hS hf hw hQ
  have hE := (Thermal.Dose.Sphere.Scale.measured hν hS hf hw hQ).2.1 (candidate f Q)
  exact on_kernel hν hS hf hQ hc hs ha ⟨μ,R,hR⟩ hfloor hspin hfull hb hE he
    (he'.trans (by norm_num))

end Level

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
