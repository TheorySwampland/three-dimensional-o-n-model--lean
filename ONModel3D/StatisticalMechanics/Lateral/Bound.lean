module

public import ONModel3D.StatisticalMechanics.Lateral.Average
public import ONModel3D.StatisticalMechanics.Lateral.Area
public import ONModel3D.StatisticalMechanics.Lateral.Estimate
public import ONModel3D.StatisticalMechanics.Lateral.Orbit
public import ONModel3D.StatisticalMechanics.Lateral.Coset
public import ONModel3D.StatisticalMechanics.Lateral.Line

/-! Local square sums in ising-ii/lateral.md, lines 14–30, and
os/vector/surface.md, lines 73–96. The area bound requires only the
ordinary finite-volume comparison. The stronger input of subarea entropy
is kept separate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Lateral

open Filter MeasureTheory
open scoped Topology

open Prism Prism.Spectrum LayerChain

variable {N : ℕ+} {S B : Finset Site} {k : Fin 3} {β : ℝ}
  {μ ν : ProbabilityMeasure (SpinConfiguration N)}
variable {u v : Site}

/-- A translated skew insertion costs a bounded multiple of the relative
entropy on any window containing all the translated pairs. -/
theorem probe_bound (hβ : 0 ≤ β)
    (hu : ∀ ρ, IsTranslationInvariant ρ → IsGibbsState β ρ → ρ = ν) (hg : IsGibbsState β ν)
    (hS : ∀ y ∈ S, y k = 0) (a d : C(Pattern N S,ℝ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ μ, IsGibbsState β μ → ∀ I Λ : Finset Site,
      (∀ x ∈ I, move x (window k S) ⊆ Λ) →
        (∑ x ∈ I, response μ (probe β k a d) x ^ 2) ≤ K * entropy β Λ μ ν := by
  apply exists_response_bound _ _ (depends_probe β k a d) (penalty_nonneg hβ a d) ν hg
  intro I hd t
  refine factors_stationary hβ hu hS a d ?_ t
  have he (x : Site) : move x S ⊆ move x (window k S) := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hz
    exact (mem_move x y).mpr (Finset.mem_union_left _ hy)
  exact fun x hx y hy hxy => (hd x hx y hy hxy).mono (he x) (he y)

theorem probe_area (hβ : 0 ≤ β)
    (hu : ∀ ρ, IsTranslationInvariant ρ → IsGibbsState β ρ → ρ = ν) (hg : IsGibbsState β ν)
    (hS : ∀ y ∈ S, y k = 0) (a d : C(Pattern N S,ℝ)) :
    ∃ A : ℝ, ∀ᶠ L : ℕ in atTop, ∀ μ, IsGibbsState β μ →
      (∑ x ∈ box L, response μ (probe β k a d) x ^ 2) ≤ A * (L:ℝ)^2 := by
  obtain ⟨K,hK,hb⟩ := probe_bound hβ hu hg hS a d
  exact response_area hK hb

theorem sparse_of_entropy (hβ : 0 ≤ β)
    (hu : ∀ ρ, IsTranslationInvariant ρ → IsGibbsState β ρ → ρ = ν) (hg : IsGibbsState β ν)
    (hm : IsGibbsState β μ)
    (he : Tendsto (fun L : ℕ => entropy β (box L) μ ν / (L:ℝ)^2) atTop (𝓝 0))
    (hS : ∀ y ∈ S, y k = 0) (a d : C(Pattern N S,ℝ)) :
    Sparse μ (probe β k a d) := by
  obtain ⟨K,_,hb⟩ := probe_bound hβ hu hg hS a d
  exact sparse_of_le he (fun L M => hb μ hm (box L) (box M))

variable (hβ : 0 ≤ β)
    (hu : ∀ ρ, IsTranslationInvariant ρ → IsGibbsState β ρ → ρ = ν) (hg : IsGibbsState β ν)
    (hm : IsGibbsState β μ)
    (hi : ∀ p q : ℤ, p • u + q • v = (0 : Site) → p = 0 ∧ q = 0)
    (ha : translate u μ = μ) (hb : translate v μ = μ)
include hβ hu hg hm hi ha hb

theorem probe_cosets (hS : ∀ y ∈ S, y k = 0) (a d : C(Pattern N S,ℝ)) :
    ∃ C : ℝ, ∀ J : Finset Site, (∀ x ∈ J, ∀ y ∈ J, ∀ p q : ℤ,
      p • u + q • v + x = y → x = y) → (∑ x ∈ J, response μ (probe β k a d) x ^ 2) ≤ C := by
  obtain ⟨A,hA⟩ := probe_area hβ hu hg hS a d
  exact coset_bound hi (response_periodic ha _) (response_periodic hb _) (hA.mono fun _ h => h μ hm)

theorem summable_normal {l : Fin 3} (hu₀ : u l = 0) (hv₀ : v l = 0)
    (hS : ∀ y ∈ S, y k = 0) (a d : C(Pattern N S,ℝ)) (x : Site) :
    Summable (fun z : ℤ => response μ (probe β k a d) (Pi.single l z + x) ^ 2) := by
  obtain ⟨_,h⟩ := probe_cosets hβ hu hg hm hi ha hb hS a d
  exact summable_line h hu₀ hv₀ x

theorem tendsto_normal {l : Fin 3} (hu₀ : u l = 0) (hv₀ : v l = 0)
    (hS : ∀ y ∈ S, y k = 0) (a d : C(Pattern N S,ℝ)) (x : Site) :
    Tendsto (fun z : ℤ => response μ (probe β k a d) (Pi.single l z + x)) cofinite (𝓝 0) := by
  obtain ⟨_,h⟩ := probe_cosets hβ hu hg hm hi ha hb hS a d
  exact tendsto_line h hu₀ hv₀ x

end QFTModel.ONModel3D.StatisticalMechanics.Lateral
end
