module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Column.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Flip.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Endpoint.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Separation

/-! At a support pair the annular derivative gives a vanishing
two-by-two determinant in each orientation of the buffered column.
The common factor is strictly positive and drops out. -/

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

open Thermal.Infrared
open Thermal.Infrared.Wedge (matrix legs)
open Thermal.Infrared.Replica
open Thermal.Dose.Leg.Insert (buffer_small)
open Double (determinant)

variable {d e : ℝ} (hu : Δ ≤ 3/4)

private theorem twist_fixed {v : Magnetic K Δ} (hv : Thermal.Dose.Leg.flip K Δ i v = v) (b : Bool) :
    twist K Δ i b v = v := by
  cases b
  · exact hv
  rfl

include hν hS hf hQ hw

theorem compare (hx : x ∈ neutral r.K Δ) (hy : y ∈ neutral r.K Δ)
    (ht : Thermal.Dose.Leg.flip r.K Δ i y = y) (b : Bool)
    (hk : 0 < buffer k ∧ buffer k < 1/4) :
    determinant (vacuum r.K Δ) x y (p.point (separation k) (ends i k b)) =
      (2 * (buffer k)^Δ)^2 * determinant (vacuum r.K Δ) x y (column r.K Δ i k b) := by
  have hv := vacuum_mem r.K Δ
  have ha {z w : Magnetic r.K Δ} (hz : z ∈ neutral r.K Δ) (hw' : w ∈ neutral r.K Δ) :=
    entry hν hS hf hQ r p hw hz hw' i b hk
  rw [determinant,determinant,ha hx hy,ha hv hv,ha hx hv,
    ha hv hy,twist_fixed ht,twist_fixed (flip_vacuum p.geometry i)]
  ring

theorem vanish (hx : x ∈ neutral r.K Δ) (hy : y ∈ neutral r.K Δ)
    (hc : ⟪x,vacuum r.K Δ⟫_ℝ = 0) (he : Eigen (magneticExtension r.K) Δ e y)
    (ho : ⟪x,y⟫_ℝ = 0) (ht : Thermal.Dose.Leg.flip r.K Δ i y = y)
    (hp : ∀ s, 0 < s → s < 1/4 → p.Positive hu s x y) (d : ℝ) :
    ∀ᶠ k in atTop, ∀ b, Thermal.Dose.Neutral.wedge (matrix i (legs i d e x y) k b)
      false true = 0 := by
  filter_upwards [buffer_small] with k hk b
  obtain ⟨hs,hb⟩ := zone hk
  have hz : ⟪x,flow (magneticExtension r.K) Δ (separation k) y⟫_ℝ = 0 := by
    rw [he _ ⟨hs,hb.le.trans (by norm_num)⟩,real_inner_smul_right,ho,mul_zero]
  have hd := p.detect_boundary hu hs hb hc hz (hp _ hs hb)
    (outer i k b) (inner_radius i b hk.1)
  rw [compare hν hS hf hQ r p hw hx hy ht b hk] at hd
  have hpos : 0 < 2 * buffer k ^ Δ := mul_pos zero_lt_two (Real.rpow_pos_of_pos hk.1 _)
  have hzero := (mul_eq_zero.mp hd).resolve_left (pow_pos hpos 2).ne'
  rw [← Endpoint.value r p.geometry hw,Endpoint.tangent,real_inner_smul_right,
    Endpoint.reading,← determinant,hzero,mul_zero]

end Column

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
