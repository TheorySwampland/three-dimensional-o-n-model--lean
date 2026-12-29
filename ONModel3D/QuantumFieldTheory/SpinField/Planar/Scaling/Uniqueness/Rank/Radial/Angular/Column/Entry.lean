module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Column.Basis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Column.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Column.Swap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Neutral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Ground.Trace

/-! On the neutral subspace the two colors have equal matrix entries.
Removing the normalization from the central flow therefore gives
twice the corresponding undressed column coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial hiding step shrink
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

open Thermal.Dose.Leg (half pair pair_lt half_twice flip normalized)
open Thermal.Dose.Leg.Insert (site site_radius action action_basis buffer neutral)
open Thermal.Infrared.Replica.Endpoint (field middle column)
open Thermal.Crossing (Spectrum)
open NonGaussian.Pairing (WordBound)

namespace Column

variable {Q : FieldLaw 2} {μ : Spectrum} {i : Fin 3} {k : ℕ} {b : Bool}

open Thermal.Dose.Neutral.Dipole (vacuum)
open Thermal.Infrared.Wedge.Ground (vacuum_mem)
open NonGaussian (betaChi)
variable {ν : Thermal.Bond.State} {S : LatticeFamily} {f : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hQ : Q ∈ clusterLaws ν S f) (r : Thermal.Bond.Radial Q Δ μ)
    (p : Profile r.K Δ) (hw : WordBound Q) {x y : Magnetic r.K Δ}

include hν hS hf hQ hw

theorem entry (hx : x ∈ neutral r.K Δ) (hy : y ∈ neutral r.K Δ)
    (i : Fin 3) (b : Bool) (hk : 0 < buffer k ∧ buffer k < 1/4) :
    ⟪x,p.point (separation k) (ends i k b) y⟫_ℝ =
      (2 * (buffer k)^Δ) * ⟪x,column r.K Δ i k b (twist r.K Δ i b y)⟫_ℝ := by
  have h := boundary_place (zone hk).1 (zone hk).2 (outer i k b) (inner_radius i b hk.1)
  have ht : UnitRadius (buffer k) := ⟨hk.1,hk.2.le.trans (by norm_num)⟩
  rw [neutral_eq] at hy
  let L := (innerSL ℝ x).comp (p.point (separation k) (ends i k b))
  let B := (innerSL ℝ x).comp ((column r.K Δ i k b).comp (twist r.K Δ i b))
  refine ContinuousLinearMap.eqOn_closure_span (f := L) (g := (2 * (buffer k)^Δ) • B)
    (s := balanced r.K Δ) ?_ hy
  rintro _ ⟨a,ha,rfl⟩
  change ⟪x,p.point (separation k) (ends i k b) (a.value r.K Δ)⟫_ℝ =
    (2 * (buffer k)^Δ) * ⟪x,column r.K Δ i k b
      (twist r.K Δ i b (a.value r.K Δ))⟫_ℝ
  rw [p.colors h,inner_add_right,pair_swap hν hS hf hQ r p.geometry hx h a ha,
    fixed_color r p.geometry hw ht h,real_inner_smul_right]
  ring

end Column

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
