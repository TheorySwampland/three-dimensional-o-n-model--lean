module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel.Positive

/-! Four-point resolution of any scaled, conformal heated realization.
The support floor is taken from actual magnetic antipodal projections.
No atomicity, discrete energy spectrum or gap is required. -/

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
open Reheat.Reconstruction.Spectral
open Crossing (Sector)
open Finsupp (linearCombination)

variable {g : Sector} {c : Node →₀ ℝ}

variable (hS : IsRawField S) (hP : P ∈ Reheat.family S) (ht : Scales P Δ)
    (hΔ : 1/2 ≤ Δ) (hc : Conformal (Reheat.componentKernel P) Δ)

include hS hP ht hΔ hc

theorem positiveAt (he : Floor (Reheat.componentKernel P) Δ e) : PositiveAt P Δ e := by
  have h := Sphere.geometry hS hP ht (by linarith) hc
  obtain ⟨_,_,_,hr⟩ := hP
  exact positive h (Pair.unitVacuum h) (Sphere.separated hr hS ht) hΔ he

theorem resolution (he : Floor (Reheat.componentKernel P) Δ e) :
    ∃ μ : Crossing.Spectrum, Crossing.Resolution (Reheat.componentKernel P 4) Δ μ ∧
      Crossing.Spectrum.SpinBound μ ∧ ∀ᵐ x ∂μ .singlet, e ≤ x.1 := by
  have hh := positiveAt hS hP ht hΔ hc he
  obtain ⟨_,_,_,hr⟩ := hP
  exact (positive_iff hr hS ht).mp hh

theorem channel (he : Floor (Reheat.componentKernel P) Δ e) : Infrared.Channel P Δ e := by
  obtain ⟨_,hu,hv,hw⟩ := resolution hS hP ht hΔ hc he
  obtain ⟨_,_,_,hr⟩ := hP
  exact hr.channel hS hc hu hv hw

theorem automatic : Floor (Reheat.componentKernel P) Δ (2*Δ) := by
  have h := Sphere.geometry hS hP ht (by linarith) hc
  obtain ⟨_,_,_,hr⟩ := hP
  exact floor h (Pair.unitVacuum h) (Sphere.separated hr hS ht) le_rfl

/-- In particular the ordinary resolution and spin bound require no
spectral hypothesis on any measured dipole. -/
theorem standard :
    ∃ μ : Crossing.Spectrum, Crossing.Resolution (Reheat.componentKernel P 4) Δ μ ∧
      Crossing.Spectrum.SpinBound μ ∧ ∀ᵐ x ∂μ .singlet, 2*Δ ≤ x.1 :=
  resolution hS hP ht hΔ hc (automatic hS hP ht hΔ hc)

omit hS hP ht hΔ hc in
theorem axis_pair (h : UnitTwoPoint K Δ) (r : ℝ) (hr : 0 < r) :
    K 2 ![0,0] ![0,Pi.single 0 r] = r^(-2*Δ) := by
  have he : (0:Point 2) ≠ Pi.single 0 r := by
    intro he
    have hh := congrFun he 0
    simp only [Pi.zero_apply,Pi.single_eq_same] at hh
    exact hr.ne hh
  rw [h _ _ _ _ he,ite_eq_left rfl,zero_sub,interaction_radius,radius_neg]
  simp [radius,Pi.single_apply,Real.sqrt_sq hr.le]

omit hΔ in
theorem margin (hl : 1/2 < Δ) (hu : Δ ≤ 3/4) (he : Floor (Reheat.componentKernel P) Δ e) :
    e + 1/1000 < min (4*Δ) (11/4) := by
  obtain ⟨_,hr,hs,he'⟩ := resolution hS hP ht hl.le hc he
  obtain ⟨_,_,_,hh⟩ := hP
  obtain ⟨_,_,hm,hk,_,_,hp⟩ := hh.canonical hS ht
  exact hr.normalized_margin (Sphere.comparison hh hS) hm.1 hk hc (axis_pair hp) hs hl hu he'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel
end
