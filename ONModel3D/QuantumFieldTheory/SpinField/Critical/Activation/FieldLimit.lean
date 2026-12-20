module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Field

/-! For a fixed patch cancel the inside field by its inverse
density. The remaining field is constant in the overwrite integral
of PhaseDiagram.TorusDLR. This verifies the local-limit step used in
os/vector/trade.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped ENNReal NNReal Topology
open Filter

variable {N : ℕ+} {i j : Fin N}

def patchTotal (e : Fin N) (Λ : Finset Site) (σ : SpinConfiguration N) : ℝ :=
  ∑ x ∈ Λ, (σ x).val e

theorem continuous_patchTotal (e : Fin N) (Λ : Finset Site) :
    Continuous (patchTotal e Λ) :=
  continuous_finsetSum _ fun x _ => (EuclideanSpace.proj e).continuous.comp (continuous_spin N x)

section Finite

variable {Λ S : Finset Site} {T : Type} [AddCommGroup T] [Fintype T] {q : Site →+ T}

private theorem exterior_total (e : Fin N) (hi : Set.InjOn q (Λ : Set Site))
    (σ : PeriodicConfig N T) :
    ∃ d : ℝ, ∀ η : Pattern N Λ, let τ := overwrite (patchEmbedding q Λ hi) σ η
      total e τ = d + patchTotal e Λ (extendPeriod q τ) := by
  classical
  refine ⟨∑ t ∈ Finset.univ \ Λ.image q, (σ t).val e,fun η => ?_⟩
  intro τ
  rw [total,← Finset.sum_sdiff (Finset.subset_univ (Λ.image q)),Finset.sum_image hi]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  have hm : t ∉ Set.range (patchEmbedding q Λ hi) := by
    rintro ⟨x,hx⟩
    exact (Finset.mem_sdiff.mp ht).2 (Finset.mem_image.mpr ⟨x.val,x.property,hx⟩)
  rw [show τ t = σ t from overwrite_outside _ _ _ hm]

theorem integral_patch_cancel (e : Fin N) (β h : ℝ)
    (hp : Set.InjOn q (↑(neighborhood Λ ∪ S) : Set Site)) (F : C(Pattern N S,ℝ)) :
    (∫ σ, (observe F σ - resample β Λ (observe F) σ) * Real.exp (-(h * patchTotal e Λ σ))
      ∂(fieldState β q e h).toMeasure) = 0 := by
  let G := fun σ => observe F σ - resample β Λ (observe F) σ
  have hg : Continuous G := (observe F).continuous.sub (continuous_resample _ _ _)
  have ha : Continuous fun σ => G σ * Real.exp (-(h * patchTotal e Λ σ)) :=
    hg.mul (((continuous_patchTotal e Λ).const_mul h).neg.rexp)
  rw [fieldState,integral_periodLaw _ _ ha,integral_fieldLaw,integral_torusLaw]
  refine div_eq_zero_iff.mpr (.inl (div_eq_zero_iff.mpr (.inl ?_)))
  have hn : Set.InjOn q (neighborhood Λ : Set Site) := hp.mono Finset.subset_union_left
  have hi := hn.mono (subset_neighborhood Λ)
  let j := patchEmbedding q Λ hi
  apply integral_spinProduct_zero_of_overwrite j
  · exact (((ha.comp (continuous_extendPeriod N q)).mul
      ((continuous_total e T).const_mul h).rexp).mul
      (continuous_torusWeight N β q)).integrable_of_hasCompactSupport (.of_compactSpace _)
  intro σ
  obtain ⟨c,hc⟩ := factor_torusWeight β hn σ
  obtain ⟨d,hd⟩ := exterior_total e hi σ
  have he (η : Pattern N Λ) : G (extendPeriod q (overwrite j σ η)) =
      G (fillRegion Λ (extendPeriod q σ) η) := overwrite_local_identity β hp F σ η
  have ht (η : Pattern N Λ) : total e (overwrite j σ η) =
      d + patchTotal e Λ (extendPeriod q (overwrite j σ η)) := hd η
  have hw (η : Pattern N Λ) : torusWeight β q (overwrite j σ η) =
      weight β Λ (fun x => (extendPeriod q σ x).val) η * c := hc η
  have hz := congrArg (fun x : ℝ => x * (c * Real.exp (h*d)))
    (integral_centered β Λ (observe F) (extendPeriod q σ))
  rw [zero_mul,← integral_mul_const] at hz
  refine Eq.trans ?_ hz
  apply integral_congr_ae
  filter_upwards with η
  rw [he,ht,hw,mul_assoc (G _) (Real.exp _) (Real.exp _),← Real.exp_add,
    show -(h * patchTotal e Λ (extendPeriod q (overwrite j σ η))) +
      h * (d + patchTotal e Λ (extendPeriod q (overwrite j σ η))) = h*d by ring]
  dsimp only [G]
  ring

end Finite

variable {ι : Type*} {l : Filter ι}
  {T : ι → Type} [∀ m, AddCommGroup (T m)] [∀ m, Fintype (T m)]
  {p : ∀ m, Site →+ T m} {h : ι → ℝ} {β : ℝ} {e : Fin N}

theorem gibbs_of_field_tendsto [l.NeBot] {ν : ProbabilityMeasure (SpinConfiguration N)}
    (hh : Tendsto h l (𝓝 0))
    (hp : ∀ S : Finset Site, ∀ᶠ m in l, Set.InjOn (p m) (S : Set Site))
    (hu : Tendsto (fun m => fieldState β (p m) e (h m)) l (𝓝 ν)) :
    IsTranslationInvariant ν ∧ IsGibbsState β ν := by
  refine ⟨(isClosed_translationInvariant N).mem_of_tendsto hu
    (Eventually.of_forall fun m => stationary_fieldState _ _ _ _),?_⟩
  rw [isGibbsState_iff]
  intro Λ S F
  let G : C(ℝ × SpinConfiguration N,ℝ) :=
    ⟨fun z => (observe F z.2 - resample β Λ (observe F) z.2) *
      Real.exp (-(z.1 * patchTotal e Λ z.2)),
      (((observe F).continuous.sub (continuous_resample _ _ _)).comp continuous_snd).mul
        (continuous_fst.mul ((continuous_patchTotal e Λ).comp continuous_snd)).neg.rexp⟩
  have hj := tendsto_integral_joint hh hu G
  have hz := tendsto_nhds_unique (hj.congr' (f₂ := fun _ => (0 : ℝ)) (by
    filter_upwards [hp (neighborhood Λ ∪ S)] with m hm
    exact integral_patch_cancel e β (h m) hm F)) tendsto_const_nhds
  simp only [G,ContinuousMap.coe_mk,zero_mul,neg_zero,Real.exp_zero,mul_one] at hz
  rw [integral_sub ((observe F).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((continuous_resample β Λ (observe F)).integrable_of_hasCompactSupport (.of_compactSpace _))]
    at hz
  exact sub_eq_zero.mp hz

theorem field_magnetization_tendsto_zero (e : Fin N)
    (hm : spontaneousMagnetization N β = 0) (hh : Tendsto h l (𝓝 0))
    (hp : ∀ S : Finset Site, ∀ᶠ m in l, Set.InjOn (p m) (S : Set Site)) :
    Tendsto (fun m => magnetization (fieldState β (p m) e (h m))) l (𝓝 0) := by
  rw [tendsto_iff_ultrafilter]
  intro U hU
  let u := fun m => fieldState β (p m) e (h m)
  have hu : Tendsto u U (𝓝 (U.map u).lim) := (U.map u).le_nhds_lim
  obtain ⟨ht,hg⟩ := gibbs_of_field_tendsto (hh.mono_left hU)
    (fun S => (hp S).filter_mono hU) hu
  have hz : magnetization (U.map u).lim = 0 :=
    norm_le_zero_iff.mp ((norm_magnetization_le ht hg).trans_eq hm)
  exact hz ▸ (((continuous_magnetization N).tendsto _).comp hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
end
