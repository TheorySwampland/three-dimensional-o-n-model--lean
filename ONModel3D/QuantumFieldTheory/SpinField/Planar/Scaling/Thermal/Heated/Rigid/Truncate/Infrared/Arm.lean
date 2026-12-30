module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Endpoint.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Endpoint.Face

/-! An arm at a fixed fraction of the observation width, with the same unit on each component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Scale

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry Stress.Insertion.Radial
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row gibbsAverage)
open Dose.Leg (Geometry Magnetic)
open scoped Topology InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ e h d γ : ℝ}

open Stress.Fixed.Construction.Visible.Endpoint (hole steps outerWidth)
open Infrared.Endpoint (arm_bound unit_val face face_bound)

variable (m : Scale S Q Δ) (r : Bond.Radial Q Δ μ) (hd : RadialData r e)

def spin (i : ℕ) (j : Fin 2) : Observable := fun σ => m.unit r i * (σ 0).val j

theorem spin_wall (i s : ℕ) (j : Fin 2) (σ : SpinConfiguration 2) :
    |gibbsAverage (m.β i) (box (s-1)) (m.spin r i j) σ| ≤
      m.unit r i * Dose.arm (m.β i) (box (s-1)) 0 := by
  have he : gibbsAverage (m.β i) (box (s-1)) (m.spin r i j) σ =
      m.unit r i * face (m.β i) s 0 j σ := by
    rw [gibbsAverage]
    change ∫ τ : SpinConfiguration 2, m.unit r i * (τ 0).val j
      ∂(updateLaw (m.β i) (box (s-1)) σ).toMeasure = _
    rw [integral_const_mul,Infrared.Endpoint.face,← integral_updateLaw]
    have hh : hole s 0 = box (s-1) := by
      ext x
      simp [hole]
    rw [hh]
    rfl
  rw [he,abs_mul,abs_of_pos (m.unit_pos r i)]
  exact mul_le_mul_of_nonneg_left (face_bound (m.rows i).pos.le s 0 j σ) (m.unit_pos r i).le

include hd in
theorem spin_bound {q : ℝ} (hq : 0 < q) :
    ∃ A > (0:ℝ), ∀ᶠ i in atTop, ∀ (j : Fin 2) (σ : SpinConfiguration 2),
      |gibbsAverage (m.β i) (box (⌊q * m.u i⌋₊-1)) (m.spin r i j) σ| ≤ A := by
  let p : ℕ → ℕ+ := fun i => ⟨m.u i,m.pos i⟩
  obtain ⟨A,hA,h⟩ := arm_bound m.raw m.realized m.hs (p := p) m.width hq
  refine ⟨A,hA,?_⟩
  filter_upwards [h 0] with i hi j σ
  refine (m.spin_wall r i _ j σ).trans ?_
  have hw : outerWidth (p i) 0 = p i := by
    apply Subtype.ext
    change (256:ℕ)^0 * (p i).val = (p i).val
    rw [pow_zero,one_mul]
  rw [unit_val,pow_zero,Real.one_rpow,mul_one,hw] at hi
  rw [unit,hd.unit]
  exact hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Scale
end
