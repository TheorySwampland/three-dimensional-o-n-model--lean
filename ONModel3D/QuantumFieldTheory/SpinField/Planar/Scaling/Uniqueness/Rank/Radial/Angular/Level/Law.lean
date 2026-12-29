module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Level.Rank
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Level.Minimum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Column.Amplitude
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Equality
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Scalar.Step

/-! For a measured radial kernel the dipole law detects every
nonzero dual vector. Orthogonally supporting vectors are then ruled
out by the two oriented one-spin columns. -/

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

variable {ν : Thermal.Bond.State} {S : LatticeFamily} {f : RealTest}
    {Q : FieldLaw 2} {μ : Spectrum} (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f)
    (r : Thermal.Bond.Radial Q Δ μ) {p₀ : Profile r.K Δ}
    {D : ProperCone ℝ (Copies r.K Δ)}

include hν hS hf hQ

theorem rank [FiniteDimensional ℝ (front r.K Δ e)]
    (h : Bottom r.K Δ e) (hc : Preserved p₀ hu D) (hs : Seeded D) (ha : Acute D)
    (hfloor : Channel.Floor r.K Δ e)
    (hspin : Thermal.Infrared.Spin.Sector (Thermal.Infrared.Pair.centered r.K Δ))
    (hfull : Full r.K Δ)
    (hb : FiniteDimensional ℝ (Band (magneticExtension r.K) Δ (Δ+1)))
    (he : 1 ≤ e) (he' : e < 3) :
    Module.finrank ℝ (front r.K Δ e) ≤ 1 := by
  have hw := Thermal.Bond.cluster_wick hν hS hf hQ
  have hv := vacuum_unit r p₀.geometry
  have ho := Wedge.Kernel.scaled_orthogonal
    (Equator.Rigid.cluster_orthogonal hν hS hQ) r.unit.val
  have hd := zero_lt_one.trans_le he
  refine h.rank hc ha hv hd ?_ ?_
  · intro x hx hx' hn
    obtain ⟨hm,hz⟩ := centered_iff.mp hx.1
    exact (hs.positive hv hz hx').visible p₀.geometry hv hspin hfloor he
      (lt_add_one _) he' (h.eigen p₀ hx) hm hz hn
  intro i x hx y hy hxy ht hp
  obtain ⟨hm,hz⟩ := centered_iff.mp hx.1
  have hn := (centered_iff.mp hy.1).1
  have hu' := h.eigen p₀ hx
  have hv' := h.eigen p₀ hy
  exact Column.amplitude hν hS hf hQ r p₀ hw hu
    (Wedge.Kernel.real_sector r ho p₀.geometry hfull) hb hd hd hm hn hz hv'
    (Wedge.pair_law r p₀.geometry ho hspin hfloor he (lt_add_one _) he' hu' hm)
    (Wedge.pair_law r p₀.geometry ho hspin hfloor he (lt_add_one _) he' hv' hn)
    hxy ht hp

end Level

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
