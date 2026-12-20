module

public import ONModel3D.StatisticalMechanics.FixedCenter.Squeeze
public import ONModel3D.StatisticalMechanics.FixedCenter.Equality
public import ONModel3D.StatisticalMechanics.FixedCenter.AxisChange
public import ONModel3D.StatisticalMechanics.PhaseDiagram.IsotropicLimit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.ContinuousDiagram

/-! Identification of the free cube limit at a fixed site. First fix the
smaller aligned box while sending the outer radius to infinity. Only
then take a common aligned subsequence. This proves (2) of
center-plane/twoblock.md without any stationarity of the free cluster point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Radial
open scoped ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {A : Finset (Fin N)} {V : Type}

variable {D : Split A i j} {β b t : ℝ} {Λ Ω : Finset Site}
variable {μ ν : ProbabilityMeasure (SpinConfiguration N)}

theorem test_eq_of_cluster (hP : Ordered D.P) (hQ : Ordered D.Q) (hβ : 0 ≤ β)
    (hi : IsIsotropic ν)
    (ha : MapClusterPt ν atTop (fun n => aligned β i (box n)))
    (σ : ℕ → SpinConfiguration N)
    (hc : MapClusterPt μ atTop (fun n => volumeLaw β (box n) 0 (σ n)))
    (a : Site) (ht : t ∈ Set.Icc (-1:ℝ) 1) (p q : Letters Site) :
    (∫ τ, test D t p q τ ∂(translate a μ).toMeasure) =
      ∫ τ, test D t p q τ ∂ν.toMeasure := by
  let f (ρ : ProbabilityMeasure (SpinConfiguration N)) :=
    ∫ τ, test D t p q τ ∂ρ.toMeasure
  have hf : Continuous f :=
    ProbabilityMeasure.continuous_integral_continuousMap
      (⟨_,continuous_test D t p q⟩ : C(SpinConfiguration N,ℝ))
  obtain ⟨U,hU,hu⟩ := mapClusterPt_iff_ultrafilter.mp ha
  obtain ⟨W,hW,hw⟩ := mapClusterPt_iff_ultrafilter.mp hc
  have hfix (m : ℕ) (hp : support p ⊆ box m) (hq : support q ⊆ box m) :
      f (translate a μ) ∈ Set.Icc (f (aligned β j (box m))) (f (aligned β i (box m))) := by
    refine isClosed_Icc.mem_of_tendsto (((hf.comp (continuous_translate a)).tendsto μ).comp hw) ?_
    filter_upwards [(eventually_subset_box (neighborhood (move a (box m)))).filter_mono hW]
      with n hn
    exact test_move hP hQ hβ ht hp hq a hn (σ n)
  have hh : ∀ᶠ m in (U : Filter ℕ),
      f (translate a μ) ∈ Set.Icc (f (aligned β j (box m))) (f (aligned β i (box m))) := by
    filter_upwards [(eventually_subset_box (support p)).filter_mono hU,
      (eventually_subset_box (support q)).filter_mono hU] with m hp hq
    exact hfix m hp hq
  exact le_antisymm (ge_of_tendsto ((hf.tendsto ν).comp hu) (hh.mono fun _ h => h.2))
    (le_of_tendsto ((hf.tendsto ν).comp (tendsto_aligned_axis j hi hu))
      (hh.mono fun _ h => h.1))

theorem stationary_of_free_cluster (hP : Ordered D.P) (hQ : Ordered D.Q)
    (hd : Mirrors D) (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    (σ : ℕ → SpinConfiguration N)
    (hc : MapClusterPt μ atTop (fun n => volumeLaw β (box n) 0 (σ n))) :
    IsTranslationInvariant μ := by
  obtain ⟨ν,_,hv⟩ := isCompact_univ.exists_mapClusterPt (f := (atTop : Filter ℕ))
    (u := fun n => aligned β i (box n)) (by simp)
  have hi := isotropic_of_decreasing' hβ hz (decreasing D hβ.le) eventually_subset_box hv
  have hu := isotropic_of_free_cluster σ hc
  have he (a : Site) : translate a μ = ν :=
    hd.eq_of_test (hu.translate a) hi (fun _ ht => test_eq_of_cluster hP hQ hβ.le hi hv σ hc a ht)
  have h₀ := he 0
  rw [translate_zero] at h₀
  exact (translationInvariant_iff μ).mpr fun a => (he a).trans h₀.symm

theorem free_of_split (hP : Ordered D.P) (hQ : Ordered D.Q)
    (hd : Mirrors D) (hN : 2 ≤ N.val) (hβ : 0 < β)
    (hz : spontaneousMagnetization N β = 0) :
    IsFreeBoundaryState β (isotropicState N β) :=
  ((uniqueIsotropic_of_two_le hN hβ).free_iff_stationary_cluster
    (fun _ _ => poleSpin i)).mpr
      fun _ hc => stationary_of_free_cluster hP hQ hd hβ hz _ hc

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter
end
