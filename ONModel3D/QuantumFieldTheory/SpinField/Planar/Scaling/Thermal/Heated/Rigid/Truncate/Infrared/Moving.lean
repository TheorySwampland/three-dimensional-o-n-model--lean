module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Prepare

/-! Move the lattice positions and the integer width without changing the component normalization. -/

public section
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

variable (m : Scale S Q Δ) (r : Bond.Radial Q Δ μ) (hd : RadialData r e)
    {v : ℕ → ℕ} {k : ℕ} {X : Config 2 k} {y : ℕ → Fin k → Site}

theorem realization (hv : StrictMono v) :
    Reheat.Realization S (m.b ∘ v) (m.a ∘ v) (m.z ∘ v) Q := by
  have hf : Tendsto (fun i => (m.a i).val) atTop (𝓝 0) := m.realized.fine
  exact ⟨hf.comp hv.tendsto_atTop,m.realized.mass.comp hv.tendsto_atTop,
    m.realized.unit.comp hv.tendsto_atTop,
    Heated.Insertion.limit_comp m.realized.field hv.tendsto_atTop⟩

theorem position_limit (hv : StrictMono v)
    (hy : Tendsto (fun i => m.atSite (v i) ∘ y i) atTop (𝓝 X)) :
    Tendsto (fun i => position (m.a (v i)) ∘ y i) atTop (𝓝 X) := by
  refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun k => ?_
  have ht := (m.width.comp hv.tendsto_atTop).mul
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hy j) k)
  rw [one_mul] at ht
  refine ht.congr fun i => ?_
  have hu : 0 < (m.u (v i):ℝ) := Nat.cast_pos.mpr (m.pos _)
  simp only [Function.comp_apply,position,atSite,reciprocal]
  field_simp

include hd in
theorem magnetic_limit (hv : StrictMono v) (l : Fin k → Fin 2)
    (hi : Function.Injective X)
    (hy : Tendsto (fun i => m.atSite (v i) ∘ y i) atTop (𝓝 X)) :
    Tendsto (fun i => Heat.Component.reading (m.law (v i)) (m.unit r (v i)) l (y i))
      atTop (𝓝 (r.K k l X)) := by
  rw [hd.kernel]
  refine ((m.realization hv).moving_component m.raw l hi (m.position_limit hv hy)).congr fun i => ?_
  rw [Heat.Component.reading_eq,unit,hd.unit]
  rfl

include hd in
theorem unit_axis {t : ℝ} {u : ℕ → ℕ} (ht : 0 < t)
    (hu : Tendsto (fun i => (u i:ℝ)/m.u i) atTop (𝓝 t)) :
    Tendsto (fun i => m.unit r i ^ 2 * Critical.Drop.axial (m.law i) (u i)) atTop
      (𝓝 (2 * t^(-2*Δ))) := by
  have ha : Tendsto (fun i => (m.a i).val * (u i:ℝ)) atTop (𝓝 t) := by
    have hx := m.width.mul hu
    rw [one_mul] at hx
    refine hx.congr fun i => ?_
    have hv : 0 < (m.u i:ℝ) := Nat.cast_pos.mpr (m.pos _)
    field_simp
  have h := Infrared.Endpoint.axial_limit m.raw m.realized m.hs ht ha
  refine (h.const_mul 2).congr fun i => ?_
  rw [unit,hd.unit,mul_pow,Real.sq_sqrt zero_le_two,mul_assoc]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Scale
