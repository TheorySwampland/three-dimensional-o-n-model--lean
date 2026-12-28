module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Chamber
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Opening

/-! The local change of label is tested by comparisons of positive
laws. The full wall label is selected from the original near sources.
Only unequal-charge pairings have to vanish. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Chamber

open MeasureTheory Filter Critical Uniqueness
open scoped Topology ENNReal

variable {Γ : Type*} [AddCommGroup Γ] {ι : Type*} {l : Filter ι}
  {W H J D R : ι → Set Site} {L q : ι → Spin → Γ} {μ ν : ι → Measure Spin}

def branch (H J : Set Site) (L : Spin → Γ) (g : Γ) :=
  ((jointDraw J).restrict {z | L (paste H z) - L z.1 = g}).map (paste H)

instance (H J : Set Site) (L : Spin → Γ) (g : Γ) : IsFiniteMeasure (branch H J L g) := by
  unfold branch; infer_instance

theorem origin {p : Pair} (hx : p.X = 1) (hy : p.Y = 1) :
    (fieldMeasure p).toMeasure = vacuum := by
  change vacuum.withDensity (ENNReal.ofReal ∘ p.source) = _
  have he : ENNReal.ofReal ∘ p.source = 1 := by
    funext σ
    simp [Pair.source,hx,hy]
  rw [he,withDensity_one]

variable [MeasurableSpace Γ] [MeasurableSingletonClass Γ]

omit [AddCommGroup Γ] in
private theorem inherit_sector {g : Γ} (hs : Sector l μ q g) (hd : Dominates l W μ ν)
    (hq : ∀ i, Measurable (q i)) (hw : ∀ i, DependsOn (q i) (W i)) :
    Sector l ν q g := by
  let E := fun i => {σ | q i σ ≠ g}
  have hm (i) : MeasurableSet (E i) := (hq i (measurableSet_singleton g)).compl
  let X : ι → Reading := fun i => (E i).indicator (fun _ => 1)
  have hx (i) : Valid (X i) := by
    refine ⟨measurable_const.indicator (hm i),fun σ => ?_⟩
    by_cases he : σ ∈ E i <;> simp [X,he]
  have hy (i) : DependsOn (X i) (W i) := by
    intro σ τ he
    have he' : q i σ = q i τ := hw i he
    have hh : σ ∈ E i ↔ τ ∈ E i := iff_of_eq (congrArg (fun g' => g' ≠ g) he')
    unfold X
    by_cases hσ : σ ∈ E i
    · rw [Set.indicator_of_mem hσ,Set.indicator_of_mem (hh.mp hσ)]
    rw [Set.indicator_of_notMem hσ,Set.indicator_of_notMem (mt hh.mpr hσ)]
  have hi (P : Measure Spin) (i : ι) : (∫ σ, X i σ ∂P) = P.real (E i) :=
    integral_indicator_one (hm i)
  unfold Sector at hs ⊢
  apply (hd.transfer hx hy (hs.congr fun i => (hi (μ i) i).symm)).congr
  exact fun i => hi (ν i) i

variable [Fintype Γ] {P : ι → Γ → Pair}

theorem increment (hq : ∀ i, Measurable (q i)) (hw : ∀ i, DependsOn (q i) (W i))
    (hs : ∀ g, Sector l (fun i => (fieldMeasure (P i g)).toMeasure) q g)
    (hb : ∀ g, Dominates l W (fun i => (fieldMeasure (P i g)).toMeasure)
      (fun i => branch (H i) (J i) (L i) g)) :
    Increment l H J L q := by
  have ht (g : Γ) := inherit_sector (hs g) (hb g) hq hw
  unfold Sector at ht
  have hu := tendsto_finsetSum Finset.univ (fun g _ => ht g)
  rw [Finset.sum_const_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => measureReal_nonneg) ?_
  intro i
  let E := fun g => paste (H i) ⁻¹' {σ | q i σ ≠ g} ∩
    {z | L i (paste (H i) z) - L i z.1 = g}
  have he : {z | L i (paste (H i) z) - q i (paste (H i) z) ≠ L i z.1} ⊆ ⋃ g, E g := by
    intro z hz
    refine Set.mem_iUnion.mpr ⟨_,?_,rfl⟩
    intro h
    apply hz
    rw [h,sub_sub_cancel]
  refine (measureReal_mono he (measure_ne_top _ _)).trans ((measureReal_iUnion_fintype_le E).trans ?_)
  refine Finset.sum_le_sum fun g _ => ?_
  have hm : MeasurableSet {σ | q i σ ≠ g} := (hq i (measurableSet_singleton g)).compl
  change (jointDraw (J i)).real (E g) ≤
    (branch (H i) (J i) (L i) g).real {σ | q i σ ≠ g}
  rw [branch,map_measureReal_apply (paste_measurable _) hm,measureReal_restrict_apply
    (hm.preimage (paste_measurable _))]

variable {U : ι → Finset Site} {χ : Γ}
  {ρ : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {j : ι → ℕ} {t : ℝ}

/-- The code and all its angular sectors are consequences of the
ordinary unequal pairings. The geometric comparison in each branch is
one-sided. Only the vacuum and the chosen sector need the reverse
comparison with the full resampling law. -/
theorem clear (h : Realizes ρ S p u Q) (hS : IsRawField S) (hχ : χ ≠ 0)
    (hn : ∀ᶠ i in l, ∀ g, DependsOn (P i g).X (U i : Set Site) ∧
      DependsOn (P i g).Y (U i : Set Site)ᶜ)
    (hc : ∀ g k, k ≠ g → Tendsto (fun i =>
      ∫ σ, (P i k).X σ * (P i g).Y σ ∂vacuum) l (𝓝 0))
    (h₀ : ∀ i, (P i 0).X = 1 ∧ (P i 0).Y = 1)
    (hj : ∀ i, J i ⊆ H i) (hw : ∀ i, H i ⊆ W i) (hr : ∀ i, H i ⊆ R i)
    (hwr : ∀ i, (rim (U i) : Set Site) ⊆ W i)
    (hl : ∀ i, Measurable (L i))
    (hd : ∀ i, DependsOn (L i) (D i)) (hlw : ∀ i, DependsOn (L i) (W i))
    (ha : ∀ f : Γ → ℝ, (∀ x, f x ∈ Set.Icc (0:ℝ) 1) →
      Strong h l j t D (fun i => f ∘ L i))
    (ht : Weak h l j t H R)
    (hD : Dominates l D (fun _ => vacuum) (fun i => (fieldMeasure (P i χ)).toMeasure))
    (hR : Dominates l R (fun _ => vacuum) (fun i => (fieldMeasure (P i χ)).toMeasure))
    (hu : Dominates l W (fun i => replaced (H i) (J i)) (fun _ => vacuum))
    (hv : Dominates l W (fun i => replaced (H i) (J i))
      (fun i => (fieldMeasure (P i χ)).toMeasure))
    (hb : ∀ g, Dominates l W (fun i => (fieldMeasure (P i g)).toMeasure)
      (fun i => branch (H i) (J i) (L i) g)) :
    Clear h l j (fun i => P i χ) t := by
  obtain ⟨q,hq,hW,hs⟩ := classify hn hc
  have hq' (i) := (hW i).mono (hwr i)
  have hi := increment hq hq' hs hb
  have hz : Sector l (fun _ => vacuum) q 0 := by
    have he : (fun i => (fieldMeasure (P i 0)).toMeasure) = (fun _ => vacuum) :=
      funext fun i => origin (h₀ i).1 (h₀ i).2
    rw [← he]
    exact hs _
  exact opening h hS hχ hi hj hw hr hl hq hd hlw hq' ha ht hD hR hu hv hz (hs χ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Chamber
