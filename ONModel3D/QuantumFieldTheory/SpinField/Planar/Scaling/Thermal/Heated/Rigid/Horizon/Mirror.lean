module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Prepare

/-! The mirror product of two moving magnetic words converges
along every subsequence on which the observation plane has a
finite limiting distance in observation units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry Stress.Insertion.Radial
open Dose.Leg (Geometry Magnetic)
open NonGaussian.Pairing (WordBound)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ h d : ℝ}

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Stress.Fixed (Observable)
open Detect (Row gibbsAverage prediction)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}

namespace Scale

variable (m : Scale ν S hS p Q) (r : Bond.Radial Q Δ μ)
    {v H : ℕ → ℕ} {k : ℕ} {X : Config 2 k} {y : ℕ → Fin k → Site}

theorem magnetic_limit (hv : StrictMono v) (l : Fin k → Fin 2)
    (hi : Function.Injective X)
    (hy : Tendsto (fun i => m.atSite (v i) ∘ y i) atTop (𝓝 X)) :
    Tendsto (fun i => Heat.Component.reading (m.law (v i)) (m.unit r (v i)) l (y i))
      atTop (𝓝 (r.K k l X)) := by
  have hm : m.base.Mesh Q (m.u ∘ v) (fun i => m.pos (v i)) :=
    ⟨m.mesh.1.comp hv,Heated.Insertion.limit_comp m.mesh.2 hv.tendsto_atTop⟩
  have hs : Tendsto (fun i => (m.u (v i):ℝ) / m.n (v i)) atTop (𝓝 0) :=
    m.small.comp hv.tendsto_atTop
  exact (Tangent.ambient_spin m.base hm r (n := m.n ∘ v) (fun i => m.heat _) hs hi hy l).congr
    fun _ => (Heat.Component.reading_eq ..).symm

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
  refine (m.magnetic_limit r hv (Fin.append a.label b.label) (separated hh a b) hy).congr
    fun i => ?_
  unfold sample Heat.Component.reading
  apply integral_congr_ae
  filter_upwards with σ
  simp only [Heat.Component.test,Fin.prod_univ_add,Y,Fin.append_left,Fin.append_right,
    Function.comp_apply]

end Scale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon
end
