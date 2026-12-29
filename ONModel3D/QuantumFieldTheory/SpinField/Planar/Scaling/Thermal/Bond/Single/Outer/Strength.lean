module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation.Single

/-! The scalar strength of a centered pair uses its integrated separation
power and the actual unit of the field law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open NonGaussian (betaChi)
open QFTInfra.CFT QFTInfra.Foundation Stress.Geometry
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ e a : ℝ} {A H : Infrared.Dipole}
    {hg : Dose.Leg.Geometry K Δ}
open Dose.Recovery (candidate)
open Equator.Law (dimension)
open Equator.Rigid (Measured Growth normalizedKernel)
open Bond.Stationary (spinLaw)
open Infrared Infrared.Correlation


def weight (Δ e : ℝ) (A : Infrared.Dipole) (u : Plane) :=
  density A u * radius (u 0 - u 1)^(e-2*Δ)

def strength (hg : Dose.Leg.Geometry K Δ) (e : ℝ) (H : Infrared.Dipole) :=
  ‖Channel.ground hg e‖ * ∫ u, weight Δ e H u

def prepared (Q : FieldLaw 2) (hg : Dose.Leg.Geometry K Δ) (e : ℝ) (H : Infrared.Dipole) :
    Pulse where
  pair := H
  center := ∫ ω, H.read ω ∂Q.toMeasure
  gain := (1/4:ℝ)^e * Bond.Stationary.factor Q ^ 2 / strength hg e H

def panels (A : Infrared.Dipole) : Set Plane :=
  Set.univ.pi (fun i => tsupport ⇑(block A i))

theorem panels_compact (ha : Active A) : IsCompact (panels A) := by
  refine isCompact_univ_pi fun i => ?_
  fin_cases i
  · exact ha.admissible.1.1
  exact ha.admissible.2.1

theorem panels_mem {u : Plane} (hu : density A u ≠ 0) : u ∈ panels A := by
  intro i _
  fin_cases i
  · exact subset_tsupport _ (mul_ne_zero_iff.mp hu).1
  exact subset_tsupport _ (mul_ne_zero_iff.mp hu).2

theorem panels_ne (ha : Active A) {u : Plane} (hu : u ∈ panels A) : u 0 - u 1 ≠ 0 := by
  intro he
  have hh : u 1 ∈ tsupport ⇑A.2 := hu 1 (Set.mem_univ _)
  rw [← sub_eq_zero.mp he] at hh
  exact Set.disjoint_left.mp ha.disjoint (hu 0 (Set.mem_univ _)) hh

theorem weight_zero {u : Plane} (hu : u ∉ panels A) : weight Δ e A u = 0 :=
  mul_eq_zero_of_left (not_ne_iff.mp (mt panels_mem hu)) _

theorem weight_continuous (ha : Active A) (Δ e : ℝ) : Continuous (weight Δ e A) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  by_cases hu : u ∈ panels A
  · exact (show Continuous (density A) by unfold density; fun_prop).continuousAt.mul
      ((continuous_radius.comp (continuous_apply 0 |>.sub (continuous_apply 1))).continuousAt.rpow_const
        (Or.inl (radius_pos (panels_ne ha hu)).ne'))
  exact (continuousAt_const (y := (0:ℝ))).congr
    (((panels_compact ha).isClosed.isOpen_compl.eventually_mem hu).mono
      fun _ hv => (weight_zero hv).symm)

theorem weight_integrable (ha : Active A) (Δ e : ℝ) : Integrable (weight Δ e A) := by
  apply (weight_continuous ha Δ e).integrable_of_hasCompactSupport
  exact HasCompactSupport.intro (panels_compact ha) (fun _ hu => weight_zero hu)

theorem strength_pos (hl : Level hg e a) (ha : Active H) : 0 < strength hg e H := by
  let : Measure.IsAddHaarMeasure (volume : Measure Plane) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin 2 => (volume : Measure (Point 2)))
  obtain ⟨u,hu⟩ := ha.positive
  have hp := radius_pos (panels_ne ha (panels_mem hu.ne'))
  refine mul_pos (norm_pos_iff.mpr hl.nonzero) (integral_pos_of_integrable_nonneg_ne_zero
    (x := u) (weight_continuous ha Δ e) (weight_integrable ha Δ e) (fun v => ?_)
    (mul_pos hu (Real.rpow_pos_of_pos hp _)).ne')
  exact mul_nonneg (ha.nonneg v) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer
end
