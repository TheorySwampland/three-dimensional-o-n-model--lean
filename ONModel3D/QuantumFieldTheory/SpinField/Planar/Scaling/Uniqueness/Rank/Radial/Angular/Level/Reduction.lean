module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Level.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Level.Ground
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Level.Line

/-! The physical conclusion is equality of the centered neutral band
with the line of the actual ground vector, without restricting any
other symmetry sector. -/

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

theorem reduction (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) (hQ : Q ∈ clusterLaws ν S f)
    {D : ProperCone ℝ (Copies (normalizedKernel Q) (dimension f Q))}
    {r : Profile (normalizedKernel Q) (dimension f Q)} {hh : dimension f Q ≤ 3/4}
    (hc : Preserved r hh D) (hs : Seeded D) (ha : Acute D)
    (g : Geometry (normalizedKernel Q) (dimension f Q)) :
    front (normalizedKernel Q) (dimension f Q) (candidate f Q) =
      ℝ ∙ Channel.ground g (candidate f Q) := by
  obtain ⟨_,h⟩ := (realizes_iff hν hS hf).mp hQ
  obtain ⟨he,_,hfloor,_⟩ := Wall.Read.Word.Unit.standard hν hS hf hw h
  have hr := measured hν hS hf hw hQ hc hs ha
  have hb := (Thermal.Dose.Sphere.Scale.measured hν hS hf hw hQ).2.1 (candidate f Q)
  have hn := ground_ne hν hS hf hw hQ g
  have hd := zero_lt_one.trans_le he
  refine le_antisymm (fun _ hx => line r hd hfloor hn hr hb hx) ?_
  refine Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
  have heig := Channel.ground_eigen g hd hfloor
  refine ⟨centered_iff.mpr ⟨Wedge.Ground.neutral g _,?_⟩,heig.band⟩
  have ht : UnitRadius (1/2) := ⟨by norm_num,by norm_num⟩
  have hi := flow_symm g.conformal g.bounded ht (Channel.ground g (candidate f Q))
    (vacuum _ _)
  rw [heig _ ht,flow_vacuum g ht,real_inner_smul_left] at hi
  by_contra hne
  exact (Real.rpow_lt_one ht.1.le (by norm_num) hd).ne
    (mul_right_cancel₀ hne (hi.trans (one_mul _).symm))

end Level

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
