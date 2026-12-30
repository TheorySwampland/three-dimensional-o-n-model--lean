module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon.Energy

/-! Reflection at a moving integer plane gives the infrared two-word matrix entry. -/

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

open Horizon (image entry separated)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)

variable (m : Scale S Q Δ) (r : Bond.Radial Q Δ μ) (hd : RadialData r e)
    {v H : ℕ → ℕ}

theorem position_image (i H : ℕ) (x : Site) :
    m.atSite i (axisReflection 2 (2*H) x) = image ((H:ℝ)/m.u i) (m.atSite i x) := by
  funext j
  by_cases hj : j = 2
  · subst j
    simp only [atSite,position,reciprocal,image,axisReflection,Function.update_self,ite_true]
    push_cast
    ring
  simp [atSite,position,image,axisReflection,hj]

theorem image_limit {b : Word} {x : ℕ → Fin b.length → Site} (hv : StrictMono v)
    (hH : Tendsto (fun i => (H i:ℝ)/m.u (v i)) atTop (𝓝 h)) (hx : m.Tracks b x) :
    Tendsto (fun i => m.atSite (v i) ∘ (axisReflection 2 (2*H i) ∘ x (v i))) atTop
      (𝓝 (image h ∘ b.point)) := by
  refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun k => ?_
  have hy := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hx j) k).comp hv.tendsto_atTop
  simp only [Function.comp_def,position_image,image]
  by_cases hk : k = 2
  · simp only [ite_eq_left hk]
    exact (hH.const_mul 2).sub hy
  simp only [ite_eq_right hk]
  exact hy

include hd in
theorem entry_limit {a b : Word} {x : ℕ → Fin a.length → Site} {z : ℕ → Fin b.length → Site}
    (hv : StrictMono v) (hh : 2 ≤ h)
    (hH : Tendsto (fun i => (H i:ℝ)/m.u (v i)) atTop (𝓝 h))
    (hx : m.Tracks a x) (hz : m.Tracks b z) :
    Tendsto (fun i => ∫ σ, m.sample r a x (v i) σ *
      m.sample r b z (v i) (σ ∘ axisReflection 2 (2*H i)) ∂(m.law (v i)).toMeasure)
      atTop (𝓝 (entry r.K h a b)) := by
  let Y i := Fin.append (x (v i)) (axisReflection 2 (2*H i) ∘ z (v i))
  have hy : Tendsto (fun i => m.atSite (v i) ∘ Y i) atTop
      (𝓝 (Fin.append a.point (image h ∘ b.point))) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    induction j using Fin.addCases with
    | left j =>
      simp only [Y,Function.comp_apply,Fin.append_left]
      exact (tendsto_pi_nhds.mp hx j).comp hv.tendsto_atTop
    | right j =>
      simp only [Y,Function.comp_apply,Fin.append_right]
      exact tendsto_pi_nhds.mp (m.image_limit hv hH hz) j
  refine (m.magnetic_limit r hd hv (Fin.append a.label b.label) (separated hh a b) hy).congr
    fun i => ?_
  unfold sample Heat.Component.reading
  apply integral_congr_ae
  filter_upwards with σ
  simp only [Heat.Component.test,Fin.prod_univ_add,Y,Fin.append_left,Fin.append_right,
    Function.comp_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Scale
