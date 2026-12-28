module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Tail

/-! Two crossed pairings give a rejection test on the first layer.
For a prescribed charge, no estimate involving two different
competitors is required. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open MeasureTheory Filter Critical Uniqueness
open scoped Topology
open Chamber (branch duel)

variable {ι Γ : Type*} {l : Filter ι} {H J W : ι → Set Site}
  {μ ν : ι → Measure Spin} {E : ι → Set Spin}

theorem Dominates.events (hd : Dominates l W μ ν)
    (he : ∀ᶠ i in l, Reads (W i) (E i))
    (hz : Tendsto (fun i => (μ i).real (E i)) l (𝓝 0)) :
    Tendsto (fun i => (ν i).real (E i)) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hD⟩ := hd _ hε
  filter_upwards [he,hD,hz.eventually_lt_const hδ] with i hi h₁ h₂
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg,← integral_indicator_one hi.1]
  have hx : Valid (1 : Reading) := ⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩
  exact h₁ _ (hx.mask hi.1) (hi.indicator (fun _ _ _ => rfl))
    ((integral_indicator_one hi.1).trans_lt h₂)

variable {p r : ι → Pair} {A : ι → Finset Site}

theorem support_duel
    (hx : ∀ᶠ i in l, DependsOn (p i).X (A i : Set Site))
    (hy : ∀ᶠ i in l, DependsOn (r i).X (A i : Set Site))
    (hr : ∀ᶠ i in l, (rim (A i) : Set Site) ⊆ W i) :
    ∀ᶠ i in l, Reads (W i) (duel (A i) (p i) (r i)) := by
  filter_upwards [hx,hy,hr] with i hi hj hk
  refine ⟨measurableSet_le (predict _ _).continuous.measurable
    (predict _ _).continuous.measurable,fun σ τ he => ?_⟩
  unfold Chamber.duel
  simp only [Set.mem_ofPred_eq]
  rw [(predict_depends hi).mono hk he,(predict_depends hj).mono hk he]

theorem win
    (hx : ∀ᶠ i in l, DependsOn (p i).X (A i : Set Site) ∧
      DependsOn (p i).Y (A i : Set Site)ᶜ)
    (hy : ∀ᶠ i in l, DependsOn (r i).X (A i : Set Site))
    (hc : Tendsto (fun i => ∫ σ, (r i).X σ * (p i).Y σ ∂vacuum) l (𝓝 0)) :
    Tendsto (fun i => (fieldMeasure (p i)).toMeasure.real (duel (A i) (p i) (r i))) l
      (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
    (.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hx,hy] with i hi hj
  exact Chamber.error hi.1 hj hi.2

variable [AddCommGroup Γ] {L : ι → Spin → Γ} {k : Γ}

theorem Refutes.cross
    (hx : ∀ᶠ i in l, DependsOn (p i).X (A i : Set Site) ∧
      DependsOn (p i).Y (A i : Set Site)ᶜ)
    (hy : ∀ᶠ i in l, DependsOn (r i).X (A i : Set Site) ∧
      DependsOn (r i).Y (A i : Set Site)ᶜ)
    (hr : ∀ᶠ i in l, (rim (A i) : Set Site) ⊆ W i)
    (hc : Tendsto (fun i => ∫ σ, (r i).X σ * (p i).Y σ ∂vacuum) l (𝓝 0))
    (hd : Tendsto (fun i => ∫ σ, (p i).X σ * (r i).Y σ ∂vacuum) l (𝓝 0))
    (hb : Dominates l W (fun i => (fieldMeasure (r i)).toMeasure)
      (fun i => branch (H i) (J i) (L i) k)) :
    Refutes l W H J L (fun i => (fieldMeasure (p i)).toMeasure) k := by
  have h₁ := hx.mono fun _ h => h.1
  have h₂ := hy.mono fun _ h => h.1
  have he := support_duel h₂ h₁ hr
  refine ⟨_,he,?_,hb.events he (win hy h₁ hd)⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (win hx h₂ hc)
    (fun _ => measureReal_nonneg) fun i => ?_
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro σ h
  change ¬ predict (A i) (r i).X σ ≤ predict (A i) (p i).X σ at h
  exact (lt_of_not_ge h).le

/-- This permits countably many competing preparations. The
separation of supports is eventual for each fixed preparation. -/
theorem TightChange.cross {P : ι → Γ → Pair} {g : Γ}
    (ht : TightChange l H J L)
    (hn : ∀ k, ∀ᶠ i in l, DependsOn (P i k).X (A i : Set Site) ∧
      DependsOn (P i k).Y (A i : Set Site)ᶜ)
    (hr : ∀ᶠ i in l, (rim (A i) : Set Site) ⊆ W i)
    (hc : ∀ k, k ≠ g → Tendsto (fun i =>
      ∫ σ, (P i k).X σ * (P i g).Y σ ∂vacuum) l (𝓝 0))
    (hd : ∀ k, k ≠ g → Tendsto (fun i =>
      ∫ σ, (P i g).X σ * (P i k).Y σ ∂vacuum) l (𝓝 0))
    (hb : ∀ k, k ≠ g → Dominates l W (fun i => (fieldMeasure (P i k)).toMeasure)
      (fun i => branch (H i) (J i) (L i) k)) :
    Match l W H J L (fun i => (fieldMeasure (P i g)).toMeasure) g :=
  ht.matching fun k hk => Refutes.cross (hn g) (hn k) hr (hc k hk) (hd k hk) (hb k hk)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
