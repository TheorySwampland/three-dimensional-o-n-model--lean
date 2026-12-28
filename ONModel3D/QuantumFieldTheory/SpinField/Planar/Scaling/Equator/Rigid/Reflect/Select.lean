module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect.Determine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect.Positive

/-! A single nonnegative lattice correlation at each degree distinguishes
all cluster laws. It gives joint convergence of the fields in the actual
axial unit as well as pointwise convergence of every separated word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect

open Critical Critical.Interaction Collision Filter NonGaussian Threshold QFTInfra.Foundation
open UniqueCFT.Tube (ordered_nonempty ordered_injective ordered_open)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {η : ℝ} {n : ℕ} {x : Config 2 n}

/-- The charge and the cells are the same as in the inversion test. -/
def Cauchy (ν : State) : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ x : Config 2 (m+m), Function.Injective x ∧
    ∀ᶠ y in 𝓝 x, CauchySeq (fun j => positive ν y j / (axial ν (j+1) / 2) ^ m)

variable (hg : Growth ν η) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0)

include hν

theorem cauchy_iff : Cauchy ν ↔ Stable (sites ν) := by
  simp only [Cauchy, Stable, normalized hν]

include hS hp

theorem Stable.probe_subsingleton (hs : Stable (samples ν S p)) :
    (clusterLaws ν S p).Subsingleton := by
  intro P hP Q hQ
  obtain ⟨u, hu, h₁⟩ := realization hν hS hp hP
  obtain ⟨v, hv, h₂⟩ := realization hν hS hp hQ
  obtain ⟨_, _, _, _, hk⟩ := Magnetic.reconstructs hν hS hp hP
  obtain ⟨_, _, _, _, hl⟩ := Magnetic.reconstructs hν hS hp hQ
  apply eq_of_even hν hS hp hP hQ
  intro n hn _ l
  obtain ⟨z, hz⟩ := ordered_nonempty n
  refine ⟨z, ordered_injective hz, ?_⟩
  filter_upwards [(ordered_open n).eventually_mem hz] with y hy
  exact hs.real hu hv (probe_along hν hS hp hu h₁) (probe_along hν hS hp hv h₂)
    hk hl hν (samples_lattice ν S p) hn l (ordered_injective hy)

include hg

theorem Cauchy.subsingleton (hs : Cauchy ν) : (clusterLaws ν S p).Subsingleton := by
  intro P hP Q hQ
  obtain ⟨u, hu, h₁⟩ := realization hν hS hp hP
  obtain ⟨v, hv, h₂⟩ := realization hν hS hp hQ
  apply hg.eq_of_normalized hν hS hp hP hQ
  intro n hn _ l
  obtain ⟨z, hz⟩ := ordered_nonempty n
  refine ⟨z, ordered_injective hz, ?_⟩
  filter_upwards [(ordered_open n).eventually_mem hz] with y hy
  exact ((cauchy_iff hν).mp hs).real hu hv (sites_along hg hν hS hp hu h₁)
    (sites_along hg hν hS hp hv h₂) (normalized_analytic hν hS hp hP)
    (normalized_analytic hν hS hp hQ) hν (sites_lattice ν) hn l (ordered_injective hy)

theorem Cauchy.point (hs : Cauchy ν) (hQ : Q ∈ clusterLaws ν S p)
    (l : Fin n → Fin 2) (hi : Function.Injective x) :
    Tendsto (siteReading ν l x) atTop (𝓝 (normalizedKernel Q n l x)) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine tendsto_of_subseq_tendsto fun u hu => ?_
  obtain ⟨k, P, hk, hl, _⟩ := probe_extract hν hS hp (vanishing hu)
  have hP : P ∈ clusterLaws ν S p := ⟨_, (vanishing hu).subseq hk, hl.1⟩
  obtain rfl := hs.subsingleton hg hν hS hp hP hQ
  exact ⟨k, (sites_along hg hν hS hp (hu.comp hk.tendsto_atTop) hl.1).2 n l x hi⟩

theorem Cauchy.field (hs : Cauchy ν) (hQ : Q ∈ clusterLaws ν S p) :
    HasFieldLimit atBot (law ν S (axialUnit hν)) (normalizedLaw Q) := by
  apply hg.axial_limit_of_sites hν hS hp _ hQ
  intro n _ _ l
  obtain ⟨z, hz⟩ := ordered_nonempty n
  refine ⟨z, ordered_injective hz, ?_⟩
  filter_upwards [(ordered_open n).eventually_mem hz] with y hy
  exact (hs.point hg hν hS hp hQ l (ordered_injective hy)).cauchySeq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect
end
