module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Shape.Selection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Sparse.Select
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Parity

/-! Sparse Cauchy tests on the axis-normalized lattice spins select
the full field and all moments. No growth or symmetry is assumed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Critical Critical.Interaction Collision Filter NonGaussian QFTInfra.Foundation
open Reflect (sites_lattice)
open Sparse (Agree tested_iff)

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)

include hν hS hp

theorem Shape.of_sparse
    (h : ∀ P ∈ clusterLaws ν S p, 0 < line P 1 →
      ∀ Q ∈ clusterLaws ν S p, 0 < line Q 1 →
        ∃ᶠ m in atTop, Agree (normalizedKernel P) (normalizedKernel Q) (m+m)) : Shape ν S p := by
  intro P hP hu Q hQ hv n
  obtain ⟨_, _, hr, hk⟩ := normalized_reconstruction hν hS hp hP hu
  obtain ⟨_, _, ht, hl⟩ := normalized_reconstruction hν hS hp hQ hv
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨k, rfl⟩ := he
    obtain ⟨_, ha, hm⟩ := ((h P hP hu Q hQ hv).and_eventually (eventually_ge_atTop k)).exists
    exact Sparse.descend hr hk ht hl (normalized_axis hν hS hp hP hu)
      (normalized_axis hν hS hp hQ hv) hm ha
  have hu' := (normalized_regular hν hS hp hP hu).2.1
  have hv' := (normalized_regular hν hS hp hQ hv).2.1
  intro l x hx
  exact (Stress.Color.kernel_odd hu' hr.1 hk l ho x hx).trans
    (Stress.Color.kernel_odd hv' ht.1 hl l ho x hx).symm

theorem Sparse.Tests.shape (h : Sparse.Tests ν) : Shape ν S p := by
  apply Shape.of_sparse hν hS hp
  intro P hP hu Q hQ hv
  obtain ⟨_, ha, ha'⟩ := Visible.samples hν hS hp hu hP
  obtain ⟨_, hb, hb'⟩ := Visible.samples hν hS hp hv hQ
  exact h.mono fun _ hc => ((tested_iff hν).mp hc).agree ha hb ha' hb'
    (normalized_analytic hν hS hp hP) (normalized_analytic hν hS hp hQ)
    hν (sites_lattice ν)

theorem Sparse.Tests.select (h : Sparse.Tests ν) : (clusterLaws ν S p).Subsingleton :=
  (h.shape hν hS hp).unique hν hS hp

theorem Sparse.Tests.convergence (h : Sparse.Tests ν) (hQ : Q ∈ clusterLaws ν S p) :
    HasFieldLimit atBot (law ν S (axialUnit hν)) (normalizedLaw Q) :=
  (h.shape hν hS hp).field hν hS hp hQ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
