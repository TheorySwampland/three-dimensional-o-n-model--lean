module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Form

/-! The limit tensor is isotropic, and its divergence is a one-form of orbits
whose contraction with the separation is spherical. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Recovery.Plane (Realization)
open Equator.Loop.Time
open Light.Plane (nested_le)
open Radial (Orbit Spherical)
open Stress StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Response (mesh)
open scoped Topology Matrix InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

variable {p : RealTest} {n : ℕ → ℕ} {W : Grid.Window} {Y : Grid.Marks} {k : ℕ} {hk : 1 ≤ (k:ℝ)}
    {A η d B : ℝ}

theorem stress_isotropic (K : Comparison ν W Y k hk A η d B) (hp : p ≠ 0) (hn' : Tendsto n atTop atTop)
    (hl' : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))
    (hQ : Q ∈ clusterLaws ν S p) :
    Isotropic (stress r hν hS ha hl hn hu hv ht he W Y k hk A) := by
  intro O hO x y x' y' hx hy hx' hy' hs u v u' v' w q hu' hv'
  have h₁ := stress_pairing r hν hS ha hl hn hu hv ht he K hp hn' hl' hQ hx' hy' u' v' (O *ᵥ w) (O *ᵥ q)
  have h₂ := stress_pairing r hν hS ha hl hn hu hv ht he K hp hn' hl' hQ hx hy u v w q
  refine tendsto_nhds_unique h₁ (h₂.congr' ?_)
  filter_upwards [widths_small K.rate (mul_pos K.room one_pos)] with ε hε
  obtain ⟨hM,_⟩ := K.fine 1 one_pos le_rfl ε.val ε.property hε
  have hc := entry_covariant hν hS hp hn' hl' hQ W Y k hk hM ε
  rw [hs,hu',hv',hc.paired_invariant O hO]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Recovery.Plane (Realization)
open Equator.Loop.Time
open Light.Plane (nested_le)
open Radial (Orbit Spherical)
open Stress StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Response (mesh)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter (ℕ × ℕ)}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hV : (V : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

variable {p : RealTest} {n : ℕ → ℕ} {W : Grid.Window} {Y : Grid.Marks} {k : ℕ} {hk : 1 ≤ (k:ℝ)}
    {A η d B : ℝ}

/-- One component of the divergence of the traceless stress. -/
@[expose] def flux (W : Grid.Window) (Y : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ)) (A : ℝ) (j : Fin 3)
    (q : ℝ × Radial.Plane) : Light.Plane.Hilbert hν (nested_le U hV) (ht.mono_left hu) :=
  oneForm (stress r hν hS ha hl hn hu (nested_le U hV) ht he W Y k hk A) j q

theorem stress_differentiable (K : Comparison ν W Y k hk A η d B) (hp : p ≠ 0) (hn' : Tendsto n atTop atTop)
    (hl' : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))
    (hQ : Q ∈ clusterLaws ν S p) {x : Point 2} (hx : 0 < x 0) (i j : Fin 3) :
    DifferentiableAt ℝ (fun x => stress r hν hS ha hl hn hu (nested_le U hV) ht he W Y k hk A x i j) x :=
  orbit_differentiable (time_clock hν hV (ht.mono_left hu)) (shifts hν hV (ht.mono_left hu))
    (fun i j => stress_orbit r hν hS ha hl hn hu hV ht he K hp hn' hl' hQ i j) hx i j

theorem flux_orbit (K : Comparison ν W Y k hk A η d B) (hp : p ≠ 0) (hn' : Tendsto n atTop atTop)
    (hl' : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))
    (hQ : Q ∈ clusterLaws ν S p) (j : Fin 3) :
    Orbit (Light.Plane.time hν (nested_le U hV) (ht.mono_left hu)) (plane hν hV (ht.mono_left hu))
      (flux r hν hS ha hl hn hu hV ht he W Y k hk A j) :=
  oneForm_orbit (time_clock hν hV (ht.mono_left hu)) (shifts hν hV (ht.mono_left hu))
    (fun i j => stress_orbit r hν hS ha hl hn hu hV ht he K hp hn' hl' hQ i j) j

theorem flux_spherical (K : Comparison ν W Y k hk A η d B) (hp : p ≠ 0) (hn' : Tendsto n atTop atTop)
    (hl' : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))
    (hQ : Q ∈ clusterLaws ν S p) :
    Spherical (flux r hν hS ha hl hn hu hV ht he W Y k hk A) :=
  oneForm_spherical (stress_isotropic r hν hS ha hl hn hu (nested_le U hV) ht he K hp hn' hl' hQ)
    fun _ hx i j => stress_differentiable r hν hS ha hl hn hu hV ht he K hp hn' hl' hQ hx i j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
end
