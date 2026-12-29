module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Column.Amplitude
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Column.Seed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Flip.Ground
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Level.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Scalar.Step

/-! The actual radial law supplies the word bound and joint spectral
kernel. Its one-dimensional ground pair is sufficient to test the column. -/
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


open Thermal.Infrared
open Thermal.Dose.Leg.Insert (neutral)
open Thermal.Dose.Neutral.Dipole (vacuum)
open Thermal.Dose.Neutral.Fourier (Label)
open Thermal.Dose.Recovery (candidate)
open NonGaussian (betaChi)
open Equator.Rigid (Measured normalizedKernel)
open Equator.Law (dimension)
open Stress.Fusion.Odd
open Stress.Insertion

namespace Column

variable {ν : Thermal.Bond.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}

private theorem bridge {K : Kernel 2} {Δ : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hQ : Q ∈ clusterLaws ν S f) {μ : Thermal.Crossing.Spectrum}
    (r : Thermal.Bond.Radial Q Δ μ) (hr : r.K = K)
    (p : Profile K Δ) (hu : Δ ≤ 3/4) (g : Geometry K Δ)
    {e d : ℝ} {x : Magnetic K Δ} (he : 0 < e) (ht : Channel.Floor K Δ e)
    (hd : e < d) (hx : Eigen (magneticExtension K) Δ d x) (hn : x ∈ neutral K Δ)
    (hc : ⟪x,vacuum K Δ⟫_ℝ = 0)
    (hp : ∀ s, 0 < s → s < 1/4 → ∀ a : Label 0,
      p.Positive hu s x (a.read K Δ)) :
    Wedge.Inserts d e x (Channel.ground g e) := by
  subst K
  have hy := Channel.ground_eigen g he ht
  have ho := Wedge.orthogonal g hx hy hd.ne'
  have hw := Thermal.Bond.cluster_wick hν hS hf hQ
  refine inserts hν hS hf hQ r p hw hu hn (Wedge.Ground.neutral g e) hc hy ho
    (flip_ground g 0 e) ?_ d
  exact fun s hs hs' => p.of_pair hu he ht (hp s hs hs')

theorem measured (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) (hQ : Q ∈ clusterLaws ν S f)
    (p : Profile (normalizedKernel Q) (dimension f Q)) (hu : dimension f Q ≤ 3/4)
    (g : Geometry (normalizedKernel Q) (dimension f Q)) {d : ℝ}
    {x : Magnetic (normalizedKernel Q) (dimension f Q)}
    (hd : candidate f Q < d) (he : Eigen (magneticExtension (normalizedKernel Q)) (dimension f Q) d x)
    (hn : x ∈ neutral (normalizedKernel Q) (dimension f Q))
    (hc : ⟪x,vacuum (normalizedKernel Q) (dimension f Q)⟫_ℝ = 0)
    (hp : ∀ s, 0 < s → s < 1/4 → ∀ a : Label 0,
      p.Positive hu s x (a.read (normalizedKernel Q) (dimension f Q))) :
    Wedge.Inserts d (candidate f Q) x (Channel.ground g (candidate f Q)) := by
  obtain ⟨_,h⟩ := (realizes_iff hν hS hf).mp hQ
  obtain ⟨hl,_,ht,_⟩ := Wall.Read.Word.Unit.standard hν hS hf hw h
  obtain ⟨_,r,hr,_⟩ := Thermal.Dose.Recovery.spectral hν hS hf hw hQ
  exact bridge hν hS hf hQ r hr p hu g (zero_lt_one.trans_le hl) ht hd he hn hc hp

end Column

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
