module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect.Table
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Mesh

/-! At each integer radius, two lattice spin products and a measured
second moment test all the magnetic clusters. No transformed test,
dimension, scale invariance or growth hypothesis is an input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect

open Critical Critical.Interaction Collision Filter NonGaussian QFTInfra.Foundation
open Selection.Observation (rate)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {u : ℕ → ℕ}

def mesh (j : ℕ) : Spacing := reciprocal (j+1) (Nat.succ_pos j)

def samples (ν : State) (S : LatticeFamily) (p : RealTest) (j : ℕ) : Kernel 2 :=
  fun _ l x => Magnetic.sample ν S p l (mesh j) x

def probeDimension (ν : State) (S : LatticeFamily) (p : RealTest) (j : ℕ) : ℝ :=
  -rate (law ν S (probeUnit ν S p) (mesh j)) p

theorem vanishing (hu : Tendsto u atTop atTop) : Vanishing (mesh ∘ u) :=
  (vanishing_reciprocal (r := Nat.succ) (fun _ _ h => Nat.succ_lt_succ h) Nat.succ_pos).comp hu

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)

include hν hS hp

theorem realization (hQ : Q ∈ clusterLaws ν S p) :
    ∃ u : ℕ → ℕ, Tendsto u atTop atTop ∧
      Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (u i))) atTop (𝓝 Q) := by
  obtain ⟨m, hm, ht, hl⟩ := Law.reciprocal_cluster hν hS hp hQ
  refine ⟨fun i => m i - 1, tendsto_atTop.2 fun b => ?_, hl.congr fun i => ?_⟩
  · filter_upwards [ht.eventually_ge_atTop (b+1)] with i hi
    omega
  · apply congrArg (law ν S (probeUnit ν S p))
    apply Subtype.ext
    simp only [mesh, reciprocal, Nat.sub_add_cancel (hm i)]

theorem probe_along (hu : Tendsto u atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (u i))) atTop (𝓝 Q)) :
    Along (samples ν S p) (probeDimension ν S p) u (Magnetic.kernel Q) (-rate Q p) := by
  have ha := vanishing hu
  have hw := Selection.probe_limit_of_tendsto hν hS hp ha hl
  exact ⟨(Selection.Observation.sync_rate hw p).neg, fun _ l x hx =>
    Magnetic.sample_limit hν hS hp ha hl l hx (Y := fun _ => x) tendsto_const_nhds⟩

theorem probe_iff : Matches (samples ν S p) (probeDimension ν S p) ↔ Measured ν S p := by
  rw [measured_iff hν hS hp]
  constructor
  · intro h Q hQ
    obtain ⟨u, hu, hl⟩ := realization hν hS hp hQ
    have ha := probe_along hν hS hp hu hl
    refine ⟨_, primary_at_rate hν hS hp hQ fun _ hn he l => ?_⟩
    exact (h.patch hu ha hn he l).tested hν hS hp hQ
  · intro h
    apply matches_of_limits
    intro u hu
    obtain ⟨k, Q, hk, hl, _⟩ := probe_extract hν hS hp (vanishing hu)
    have hQ : Q ∈ clusterLaws ν S p := ⟨_, (vanishing hu).subseq hk, hl.1⟩
    obtain ⟨Δ, hs, hc⟩ := h Q hQ
    refine ⟨k, _, _, probe_along hν hS hp (hu.comp hk.tendsto_atTop) hl.1, ?_⟩
    rwa [Selection.Observation.rate_eq_neg hν hS hp hQ hs, neg_neg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect
end
