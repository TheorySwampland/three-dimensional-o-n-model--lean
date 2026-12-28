module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Sparse.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.ConfigLimit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Consistency
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Lattice

/-! An arbitrary fixed-dose limit in the original critical probe unit.
Only a finite prefix of the thermal sequence may require replacement
before the band estimates apply. No condition on the mass is imposed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Anchor

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian
open QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open Length (Band)
open Length.Return (Active)
open Reheat.Sparse (Tracks table)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {T : ℕ → ℝ} {q : ℝ}
    {u : ℕ → ℕ} {P Q : FieldLaw 2}

open Classical in
def band (T : ℕ → ℝ) (q : ℝ) (u : ℕ → ℕ) (i : ℕ) : Band :=
  if h : temperature betaChi T (u i) q ∈ Set.Icc (betaChi / 2) betaChi then
    ⟨_,h⟩
  else ⟨betaChi,half_le_self NonGaussian.Threshold.betaChi_pos.le,le_rfl⟩

def mesh (u : ℕ → ℕ) (hu : ∀ i, 0 < u i) (i : ℕ) := reciprocal (u i) (hu i)

def unit (ν : State) (S : LatticeFamily) (p : RealTest) (u : ℕ → ℕ) (hu : ∀ i, 0 < u i) :=
  probeUnit ν S p ∘ mesh u hu

variable (hS : IsRawField S) (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (h : HeatedLimit ν S p T q u Q P)

include hS hT hq h

theorem field : HasFieldLimit atTop (fun i =>
    law (XY.freeState (band T q u i)) S (fun _ => unit ν S p u h.pos i) (mesh u h.pos i)) P := by
  have he : ∀ᶠ i in atTop, law (XY.freeState (temperature betaChi T (u i) q)) S
      (probeUnit ν S p) (reciprocal (u i) (h.pos i)) = law (XY.freeState (band T q u i)) S
        (fun _ => unit ν S p u h.pos i) (mesh u h.pos i) := by
    filter_upwards [Reheat.eventually_band hT hq h.strict.tendsto_atTop] with i hi
    rw [band,dite_eq_left hi]
    rfl
  exact ⟨h.heated.1.congr' he,fun n f => ⟨(h.heated.2 n f).1,
    fun i => integrable_law _ hS _ _ n f,(h.heated.2 n f).2.2.congr'
      (he.mono fun _ hi => congrArg (fun R => mixedMoment R f) hi)⟩⟩

theorem regular : FirstZero.RegularLaw P :=
  FirstZero.RegularLaw.of_limit (fun i =>
    Length.Newton.Reconstruction.law_regular (Active.band (band T q u i)) hS _ _)
    (field hS hT hq h)

theorem orthogonal : OrthogonalLaw P :=
  orthogonal_of_tendsto (field hS hT hq h).1 fun i =>
    (Active.band (band T q u i)).orthogonal_law hS _ _

theorem tracks (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0) :
    Tracks (table (band T q u) (mesh u h.pos) (unit ν S p u h.pos)) (Equator.Magnetic.kernel P) := by
  refine ⟨Eventually.of_forall fun i => ⟨_,_,_,Active.band (band T q u i),rfl⟩,
    fun n l x hx => ?_⟩
  have ha : Vanishing (mesh u h.pos) := vanishing_reciprocal h.strict h.pos
  have hb : ∀ᶠ i in atTop, (band T q u i).val ∈ Set.Ioc 0 betaChi :=
    Eventually.of_forall fun i => Length.in_band (band T q u i).property
  simp only [Equator.Magnetic.kernel,ite_eq_left hx]
  exact Heat.Component.moving hν hS hp hb ha (field hS hT hq h) l hx
    (x := fun i => cell (mesh u h.pos i) ∘ x)
    (Equator.Magnetic.rounded_limit ha tendsto_const_nhds)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Anchor
end
