module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Fuse.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Fuse.Channel

/-! A sparse inversion test along returns to a single cluster law.
The tested orders need only be unbounded, the tested points locally
dense, and each one-sided comparison frequent on the return filter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Sparse

open Critical Critical.Interaction Collision Filter NonGaussian QFTInfra.Foundation
open Reflect (Often index sites sites_lattice realization sites_along)
open Fuse (Patch Inverts inverts inverts_of_sparse normalized_bounded normalized_singular)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {η : ℝ}

def Returns (ν : State) (S : LatticeFamily) (p : RealTest) (Q : FieldLaw 2) : Prop :=
  ∃ᶠ m in atTop, Patch m (Often ν S p Q)

theorem of_returns (h : Reflect.Returns ν S p Q) : Returns ν S p Q := by
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop 2] with m hm
  obtain ⟨x, hx, hz, he, hc⟩ := h m hm
  exact ⟨x, hx, hz, he, mem_of_superset hc subset_closure⟩

variable (hg : Growth ν η) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)

include hg hν hS hp hQ

theorem Returns.primary (h : Returns ν S p Q) :
    Scales Q (index Q) ∧ Conformal (Magnetic.kernel Q) (index Q) := by
  obtain ⟨u, hu, hl⟩ := realization hν hS hp hQ
  have ha := sites_along hg hν hS hp hu hl
  have hk := normalized_analytic hν hS hp hQ
  have hi : ∃ᶠ m in atTop, Inverts (normalizedKernel Q) (index Q) (m+m) :=
    h.mono fun _ hw => inverts hν (sites_lattice ν) ha hk (hw.inversion hg hν hS hp hQ)
  apply hg.primary_of_tested hν hS hp hQ
  intro n _ hn l
  have hh := inverts_of_sparse (normalized_bounded hg hν hS hp hQ) hk
    (normalized_singular hg hν hS hp hQ) hi hn
  exact ((hh.local hν (sites_lattice ν) ha l).unscale
    (hg.unit hν hS hp hQ)).tested hν hS hp hQ

theorem Returns.complete (h : Returns ν S p Q) : Reflect.Returns ν S p Q :=
  (Reflect.returns_iff hg hν hS hp hQ).mpr ⟨_, h.primary hg hν hS hp hQ⟩

theorem returns_iff : Returns ν S p Q ↔ ∃ Δ, Scales Q Δ ∧ Conformal (Magnetic.kernel Q) Δ :=
  (show Returns ν S p Q ↔ Reflect.Returns ν S p Q from
    ⟨fun h => h.complete hg hν hS hp hQ, of_returns⟩).trans
      (Reflect.returns_iff hg hν hS hp hQ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Sparse
end
