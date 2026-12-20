module

public import ONModel3D.StatisticalMechanics.FixedCenter.AxisBoundary
import Mathlib.Topology.Ultrafilter

/-! In the aligned-boundary limit every site's axial mean is the same
infimum. Stationarizing a Gibbs cluster preserves this lower bound.
This implements center-plane/twoblock.md, lines 28–32, without assuming
stationarity of the cluster itself. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter

open Filter MeasureTheory PhaseDiagram
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β : ℝ} {i : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {ι : Type*} {l : Filter ι} {Ω : ι → Finset Site}

private theorem continuous_coordinate (i : Fin N) (x : Site) :
    Continuous (fun ρ : ProbabilityMeasure (SpinConfiguration N) =>
      magnetization (translate x ρ) i) :=
  (EuclideanSpace.proj i).continuous.comp
    ((continuous_magnetization N).comp (continuous_translate x))

theorem Decreasing.cluster_glb (hdec : Decreasing β i)
    (hΩ : ∀ S : Finset Site, ∀ᶠ n in l, S ⊆ Ω n)
    (hc : MapClusterPt ν l (fun n => aligned β i (Ω n))) (x : Site) :
    IsGLB {b : ℝ | ∃ Λ : Finset Site, ∃ y ∈ Λ,
      magnetization (translate y (aligned β i Λ)) i = b} (magnetization (translate x ν) i) := by
  constructor
  · rintro _ ⟨Λ, y, hy, rfl⟩
    have hx : x ∈ move (x - y) Λ := by simpa using (mem_move (x - y) y).mpr hy
    have he : translate x (aligned β i (move (x - y) Λ)) = translate y (aligned β i Λ) := by
      calc
        _ = translate y (translate (x-y) (aligned β i (move (x-y) Λ))) := by
          rw [translate_add, sub_add_cancel]
        _ = _ := by rw [translate_aligned]
    refine (isClosed_le (continuous_coordinate i x) continuous_const).mem_of_mapClusterPt hc ?_
    filter_upwards [hΩ (neighborhood (move (x-y) Λ))] with n hn
    exact (hdec _ _ hn x hx).trans_eq (congrArg (fun ρ => magnetization ρ i) he)
  · intro b hb
    refine (isClosed_le continuous_const (continuous_coordinate i x)).mem_of_mapClusterPt hc ?_
    filter_upwards [hΩ {x}] with n hn
    exact hb ⟨Ω n, x, hn (Finset.mem_singleton_self x), rfl⟩

theorem gibbs_of_aligned_cluster (hΩ : ∀ S : Finset Site, ∀ᶠ n in l, S ⊆ Ω n)
    (hc : MapClusterPt ν l (fun n => aligned β i (Ω n))) : IsGibbsState β ν :=
  gibbs_of_volume_cluster (b := fun _ _ => Length.pole i)
    (σ := fun _ _ => ⟨Length.pole i, mem_sphere_zero_iff_norm.mpr (Length.norm_pole i)⟩)
    tendsto_const_nhds hΩ hc

theorem Decreasing.cluster_le (hdec : Decreasing β i)
    (hΩ : ∀ S : Finset Site, ∀ᶠ n in l, S ⊆ Ω n)
    (hc : MapClusterPt ν l (fun n => aligned β i (Ω n))) (x : Site) :
    magnetization (translate x ν) i ≤ spontaneousMagnetization N β := by
  have hl (y : Site) : magnetization (translate x ν) i ≤
      ∫ σ, directionTest (Length.pole i) σ ∂(translate y ν).toMeasure := by
    change _ ≤ readings (translate y ν) _
    rw [readings_directionTest, Length.inner_pole]
    exact ((hdec.cluster_glb hΩ hc x).unique (hdec.cluster_glb hΩ hc y)).le
  obtain ⟨μ, ht, hg, hμ⟩ := exists_translationInvariant_gibbs_of_lower_bound
    (gibbs_of_aligned_cluster hΩ hc) (directionTest (Length.pole i)) hl
  change _ ≤ readings μ (directionTest (Length.pole i)) at hμ
  rw [readings_directionTest, Length.inner_pole] at hμ
  refine hμ.trans ((le_abs_self _).trans ?_)
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le _ i).trans (norm_magnetization_le ht hg)

theorem isotropic_of_decreasing (hβ : 0 < β) (hm : spontaneousMagnetization N β = 0)
    (hdec : Decreasing β i)
    (hpos : ∀ Λ : Finset Site, ∀ x ∈ Λ, 0 ≤ magnetization (translate x (aligned β i Λ)) i)
    (hΩ : ∀ S : Finset Site, ∀ᶠ n in l, S ⊆ Ω n)
    (hc : MapClusterPt ν l (fun n => aligned β i (Ω n))) : IsIsotropic ν := by
  obtain ⟨U, hU, hu⟩ := mapClusterPt_iff_ultrafilter.mp hc
  refine Sign.isotropic_of_aligned
    ⟨Length.pole i, mem_sphere_zero_iff_norm.mpr (Length.norm_pole i)⟩
    (t := fun _ => β) (Eventually.of_forall fun _ => hβ.le)
    (fun S => (hΩ S).filter_mono hU) hu ?_
  intro x
  ext j
  change magnetization (translate x ν) j = 0
  by_cases hij : i = j
  · subst j
    refine le_antisymm ((hdec.cluster_le hΩ hc x).trans_eq hm) ((hdec.cluster_glb hΩ hc x).2 ?_)
    rintro _ ⟨Λ, y, hy, rfl⟩
    exact hpos Λ y hy
  · exact (isClosed_eq (continuous_coordinate j x) continuous_const).mem_of_mapClusterPt hc
      ((hΩ {x}).mono fun _ hn => aligned_other hβ.le hij _ x (hn (Finset.mem_singleton_self x)))

theorem isotropic_of_decreasing' (hβ : 0 < β) (hm : spontaneousMagnetization N β = 0)
    (hdec : Decreasing β i) (hΩ : ∀ S : Finset Site, ∀ᶠ n in l, S ⊆ Ω n)
    (hc : MapClusterPt ν l (fun n => aligned β i (Ω n))) : IsIsotropic ν :=
  isotropic_of_decreasing hβ hm hdec (aligned_nonneg hβ.le) hΩ hc

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter
end
