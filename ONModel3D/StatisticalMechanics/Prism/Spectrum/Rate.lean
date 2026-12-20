module

public import ONModel3D.StatisticalMechanics.Prism.Spectrum.Cube
public import ONModel3D.StatisticalMechanics.Prism.Stationary

/-! Pressure sampling on one coordinate axis for the ordinary cube.
The radii and the auxiliary strip widths can both depend on the
subsequence, as in prism/sampling.md, lines 3–16 and 102–113. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Spectrum

open Filter MeasureTheory
open scoped Topology

variable {N : ℕ+} {S B : Finset Site} {β : ℝ}
open LayerChain Sampling

variable {k : Fin 3} {L : ℕ → ℕ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}

def Rate (N : ℕ+) (hβ : 0 ≤ β) (k : Fin 3) (L : ℕ → ℕ) : Prop :=
  ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧ (∀ᶠ n in atTop, r n < L n) ∧
    Tendsto (fun n => cubeSecant N hβ k (L n) (r n) - 2 * Real.log (r n : ℝ)) atTop atBot

variable {hβ : 0 ≤ β}

theorem Rate.subseq (h : Rate N hβ k L) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Rate N hβ k (L ∘ φ) := by
  obtain ⟨r,hw,hr,hb⟩ := h
  exact ⟨r ∘ φ,hw.comp hφ,hφ.eventually hr,hb.comp hφ⟩

theorem Rate.wide (h : Rate N hβ k L) : Tendsto L atTop atTop := by
  obtain ⟨r,hw,hr,_⟩ := h
  exact tendsto_atTop_mono' _ (hr.mono fun _ ht => ht.le) hw

theorem Rate.readings (h : Rate N hβ k L) {τ : ℕ → SpinConfiguration N}
    (hc : Tendsto (fun n => volumeLaw β (box (L n)) 0 (τ n)) atTop (𝓝 μ))
    (hS : ∀ x ∈ S, x k = 0) (a d : C(Pattern N S,ℝ)) :
    reading μ k (insertion β a d) 0 = reading μ k (insertion β a d) 1 := by
  have hs : ∀ᶠ n in atTop, S ⊆ face k (L n) := by
    filter_upwards [h.wide.eventually (eventually_subset_box S)] with n hn x hx
    exact Finset.mem_filter.mpr ⟨hn hx,hS x hx⟩
  obtain ⟨r,hw,hr,ht⟩ := h
  let C := max (4 * windowBound β a d) ‖insertion β a d‖
  have hu (n : ℕ) (hp : 0 < r n) (hl : r n < L n) (hi : S ⊆ face k (L n)) :=
    cube_strip hβ k hp hl hi a d (τ n) (C := C) (le_max_left _ _)
  classical
  let f (n : ℕ) := if h : 0 < r n ∧ r n < L n ∧ S ⊆ face k (L n) then
    (hu n h.1 h.2.1 h.2.2).choose else 0
  refine eq_of_strip (f := f) (C := C) k _ hw ht (le_max_right _ _) hc ?_
  filter_upwards [hw.eventually (eventually_gt_atTop 0),hr,hs] with n hp hl hi
  unfold f
  rw [dite_eq_left (And.intro hp (And.intro hl hi))]
  exact (hu n hp hl hi).choose_spec

theorem Rate.step (h : Rate N hβ k L) (hp : 0 < β) (hg : IsGibbsState β μ)
    {τ : ℕ → SpinConfiguration N}
    (hc : MapClusterPt μ atTop (fun n => volumeLaw β (box (L n)) 0 (τ n))) :
    translate (Pi.single k 1) μ = μ := by
  obtain ⟨φ,hφ,hl⟩ := hc.tendsto_subseq
  apply translate_eq_of_insertion hp hg
  intro S hS a d
  have he := (h.subseq hφ.tendsto_atTop).readings (τ := τ ∘ φ) hl hS a d
  simp only [reading,readTest_apply,Pi.single_zero,zero_add,show (1:ℤ)+1=2 by norm_num] at he
  exact Complex.ofReal_injective he

theorem Rate.stationary (h : Rate N hβ k L) (hp : 0 < β)
    {τ : ℕ → SpinConfiguration N}
    (hc : MapClusterPt μ atTop (fun n => volumeLaw β (box (L n)) 0 (τ (L n)))) :
    IsTranslationInvariant μ := by
  have hm := MapClusterPt.of_comp (u := fun n => volumeLaw β (box n) 0 (τ n)) h.wide hc
  exact stationary_of_free_step hm (h.step hp (gibbs_of_centered_cube hm) hc)

theorem Rate.tendsto (h : Rate N hβ k L) (hp : 0 < β)
    (hu : ∀ ρ, IsTranslationInvariant ρ → IsGibbsState β ρ → ρ = ν)
    (τ : ℕ → SpinConfiguration N) :
    Tendsto (fun n => volumeLaw β (box (L n)) 0 (τ (L n))) atTop (𝓝 ν) := by
  apply tendsto_nhds_of_unique_mapClusterPt
  intro ρ hc
  have hm := MapClusterPt.of_comp (u := fun n => volumeLaw β (box n) 0 (τ n)) h.wide hc
  exact hu ρ (h.stationary hp hc) (gibbs_of_centered_cube hm)

theorem Rate.free (h : Rate N hβ k id) (hp : 0 < β)
    (hu : ∀ ρ, IsTranslationInvariant ρ → IsGibbsState β ρ → ρ = ν) :
    IsFreeBoundaryState β ν := by
  obtain ⟨τ⟩ := nonempty_of_isProbabilityMeasure ν.toMeasure
  rw [isFreeBoundaryState_iff_tendsto _ _ (fun _ => τ)]
  exact h.tendsto hp hu (fun _ => τ)

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Spectrum
end
