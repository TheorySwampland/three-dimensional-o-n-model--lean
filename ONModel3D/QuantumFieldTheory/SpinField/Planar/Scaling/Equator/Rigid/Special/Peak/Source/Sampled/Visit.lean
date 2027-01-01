module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Sampled.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Near.Sample
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Select the magnetic law and all scalar readings once per
visit. In particular the normalization, the axial law and the
terminal width model refer to the same time sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Sampled

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Peak Peak.Curvature Peak.Wall
open Final (Scene Rates series)
open Selection.Speed (spacing)
open Equator.Quiet.Profile.Primitive (Family)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {u : Ultrafilter ℕ} {z : ℕ → Sample} {E : s.Correction}

def times (z : ℕ → Sample) (i : ℕ) : ℝ := (z i).j

abbrev readings (s : Scene hν hS hp) (E : s.Correction) (z : ℕ → Sample) :=
  stepReading E z (atVisit s.initial.X z)

abbrev windows (s : Scene hν hS hp) (E : s.Correction) (z : ℕ → Sample) (r : Rates) :=
  Lattice.limits E z r.b₂ r.b r.b₄ r.b_f r.C

abbrev frames (s : Scene hν hS hp) (E : s.Correction) (z : ℕ → Sample) (r : Rates) :=
  Lattice.frame ν s.vectors s.initial.X z (windows s E z r)

structure Visit (s : Scene hν hS hp) (E : s.Correction) (z : ℕ → Sample) (u : Ultrafilter ℕ) : Prop where
  power : E.β = s.initial.A.β
  valid : ∀ i, Sample.Valid E (z i)
  depth : Tendsto (Sample.depth ∘ z) atTop atTop
  rate : Tendsto (Sample.ν ∘ z) atTop (𝓝 0)
  large : (u : Filter ℕ) ≤ atTop

namespace Visit

variable (v : Visit s E z u)

include v

theorem family :
    Family s.initial.g ν (series ν S p) s.initial.U s.vectors
      (Selection.Observation.Estimate.Discrete.signal s.R.V) s.R.t₀ E.β s.initial.τ s.initial.X := by
  rw [v.power]
  exact s.initial.family

theorem exponent : E.β+E.β < s.R.ξ := by
  rw [v.power]
  exact s.initial.space

theorem top : Tendsto (times z) atTop atTop :=
  tendsto_atTop_mono (fun i => (v.valid i).depth_le) v.depth

theorem scalar : Mixed.Scalar u (times z) (readings s E z) :=
  Mixed.sampled_scalar v.family (Set.inter_subset_right) v.valid v.depth v.rate v.large

theorem centered (r : Rates) :
    ∀ᶠ i in u, (∫ σ, (frames s E z r i).A σ ∂(frames s E z r i).ν.toMeasure) = 0 := by
  filter_upwards [(visit_primitive v.family inter_subset_right v.valid v.depth v.rate).filter_mono
    v.large,((tendsto_atStep v.valid v.depth).eventually_ge_atTop 0).filter_mono v.large]
    with i hi hm
  exact (hi.at_one s.initial.g.rate.le hm).1.mean_zero

theorem bounded (r : Rates) :
    ∀ᶠ i in u, IsBoundedObservable (frames s E z r i).A :=
  ((Lattice.visit hν v.family inter_subset_right v.valid v.depth v.rate v.large
    one_pos one_pos one_pos (c := 1) (f := 1)).bounded)

end Visit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Sampled
end
