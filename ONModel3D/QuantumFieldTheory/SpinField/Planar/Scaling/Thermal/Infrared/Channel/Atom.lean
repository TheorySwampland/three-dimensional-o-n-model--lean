module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel.Ground
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wall.Finite

/-! The first singlet seen by the physical doublet has a genuine
nonzero eigenvector. A gap above it follows from the heated wall count. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel

open Critical
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Foundation Filter MeasureTheory Stress Stress.Geometry
open Stress.Insertion Stress.Insertion.Radial
open Dose.Leg (Magnetic)
open Dose.Neutral.Dipole (unitAxis axis_unit point_unit position position_radius
  antipodal vacuum order doublet shot)
open Crossing.Mobius (frame point point_injective Interior)
open Trigonometric (Equivariant)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ t s e : ℝ} {x : Point 2} {z : ℂ} {P : FieldLaw 2}
    {S : LatticeFamily}

variable (hS : IsRawField S) (hP : P ∈ Reheat.family S) (ht : Scales P Δ)
    (hl : 1/2 < Δ) (hu : Δ ≤ 3/4) (hc : Conformal (Reheat.componentKernel P) Δ)

include hS hP ht hl hu hc

theorem isolated :
    let K := Reheat.componentKernel P
    let e := bottom K Δ
    ∃ q : ℝ, e < q ∧ q ≤ 3 ∧ Radial.Band (magneticExtension K) Δ q =
      Radial.Band (magneticExtension K) Δ e := by
  intro K e
  have hh := Sphere.geometry hS hP ht (by linarith) hc
  have hm := (bounds hS hP ht hl hu hc).2.trans_le (min_le_right _ _)
  refine band_gap hh.conformal hh.bounded ?_ (Wall.finite hS hP ht hl.le hc 3)
  unfold e K
  linarith only [hm]

theorem nonzero (h : Dose.Leg.Geometry (Reheat.componentKernel P) Δ) :
    ground h (bottom (Reheat.componentKernel P) Δ) ≠ 0 := by
  intro hz
  obtain ⟨q,hq,_,heq⟩ := isolated hS hP ht hl hu hc
  obtain ⟨t,⟨ht₁,ht₂⟩,p,hp,hx⟩ := sees hS hP ht hl hu hc hq
  have he : 0 < bottom (Reheat.componentKernel P) Δ :=
    lt_of_lt_of_le (by linarith only [hl]) (bounds hS hP ht hl hu hc).1
  have hp' := Energy.cut_perp h.conformal h.bounded
    (bottom (Reheat.componentKernel P) Δ) (shot (Reheat.componentKernel P) Δ t unitAxis)
  rw [project h he (automatic hS hP ht hl.le hc).sup ht₁ ht₂,hz,smul_zero,
    sub_zero,← heq] at hp'
  exact hx (Submodule.orthogonal_le (band_mono hp.le) hp')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel
end
