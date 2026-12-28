module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Sparse.Descend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Sparse.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect.Select

/-! The lattice samples can skip arbitrarily many orders. Each tested
order uses just one positive character and the set of tested points
need only be dense on some open patch, which can depend on the order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Sparse

open Critical Critical.Interaction Collision Filter NonGaussian Threshold QFTInfra.Foundation Reflect
open Stress.Fusion.Charge (signs)
open UniqueCFT.Tube (ordered_nonempty ordered_injective ordered_open)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {η : ℝ} {m : ℕ} {y : Config 2 (m+m)}

def Tested (ν : State) (m : ℕ) : Prop :=
  ∃ x : Config 2 (m+m), Function.Injective x ∧
    closure {z | CauchySeq (fun j => positive ν z j / (axial ν (j+1) / 2) ^ m)} ∈ 𝓝 x

def Tests (ν : State) : Prop := ∃ᶠ m in atTop, Tested ν m

variable (hg : Growth ν η) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0)

include hν

theorem tested_iff : Tested ν m ↔ Read (sites ν) m := by
  simp only [Read, Tested, normalized hν]

include hg hS hp

theorem Tests.subsingleton (hs : Tests ν) : (clusterLaws ν S p).Subsingleton := by
  intro P hP Q hQ
  obtain ⟨u, hu, h₁⟩ := realization hν hS hp hP
  obtain ⟨v, hv, h₂⟩ := realization hν hS hp hQ
  apply hg.eq_of_sparse hν hS hp hP hQ
  exact hs.mono fun _ hm => ((tested_iff hν).mp hm).agree hu hv
    (sites_along hg hν hS hp hu h₁) (sites_along hg hν hS hp hv h₂)
    (normalized_analytic hν hS hp hP) (normalized_analytic hν hS hp hQ)
    hν (sites_lattice ν)

theorem Tests.charge (hs : Tests ν) (hQ : Q ∈ clusterLaws ν S p)
    (hi : Function.Injective y) :
    Tendsto (fun j => positive ν y j / (axial ν (j+1) / 2) ^ m) atTop
      (𝓝 (channel (normalizedKernel Q) (signs m m) y)) := by
  simp only [← normalized hν]
  refine tendsto_of_subseq_tendsto fun u hu => ?_
  obtain ⟨k, P, hk, hl, _⟩ := probe_extract hν hS hp (vanishing hu)
  have hP : P ∈ clusterLaws ν S p := ⟨_, (vanishing hu).subseq hk, hl.1⟩
  obtain rfl := hs.subsingleton hg hν hS hp hP hQ
  exact ⟨k, (sites_along hg hν hS hp (hu.comp hk.tendsto_atTop) hl.1).charge _ hi⟩

theorem Tests.cauchy (hs : Tests ν) : Reflect.Cauchy ν := by
  have ha := vanishing (u := id) tendsto_id
  obtain ⟨k, Q, hk, hl, _⟩ := probe_extract hν hS hp ha
  have hQ : Q ∈ clusterLaws ν S p := ⟨_, ha.subseq hk, hl.1⟩
  intro m _
  obtain ⟨z, hz⟩ := ordered_nonempty (m+m)
  refine ⟨z, ordered_injective hz, ?_⟩
  filter_upwards [(ordered_open _).eventually_mem hz] with w hw
  exact (hs.charge hg hν hS hp hQ (ordered_injective hw)).cauchySeq

theorem tests_iff : Tests ν ↔ Reflect.Cauchy ν := by
  refine ⟨fun h => h.cauchy hg hν hS hp, fun h => Eventually.frequently ?_⟩
  filter_upwards [eventually_ge_atTop 2] with m hm
  obtain ⟨z, hz, hc⟩ := h m hm
  exact ⟨z, hz, mem_of_superset hc subset_closure⟩

theorem Tests.field (hs : Tests ν) (hQ : Q ∈ clusterLaws ν S p) :
    HasFieldLimit atBot (law ν S (axialUnit hν)) (normalizedLaw Q) :=
  (hs.cauchy hg hν hS hp).field hg hν hS hp hQ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Sparse
end
