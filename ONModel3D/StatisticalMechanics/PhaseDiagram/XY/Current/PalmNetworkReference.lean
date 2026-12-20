module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.PalmNetwork
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.ColourPair
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.DivergenceLaw

/-! Summing at reference roots reads each copy of each positive bond
exactly once. The signed sum is the excess count from the original pair
of currents, and the unsigned sum controls the root measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open MeasureTheory
open scoped ENNReal

def referenceIndex (ω : Network) : (Σ i : Fin 3, Fin (ω.1 (0,i)).1) ↪ Index where
  toFun p := ((p.1,true),p.2.val)
  inj' := by
    rintro ⟨i,k⟩ ⟨j,l⟩ h
    have he : i = j := congrArg (fun p : Index => p.1.1) h
    subst j
    have hk : k = l := Fin.ext (congrArg Prod.snd h)
    rw [hk]

theorem mem_range_referenceIndex (ω : Network) (j : Index) :
    j ∈ Set.range (referenceIndex ω) ↔ ω ∈ reference j := by
  constructor
  · rintro ⟨⟨i,k⟩,rfl⟩
    exact ⟨k.isLt,rfl⟩
  · rcases j with ⟨⟨i,b⟩,k⟩
    intro h
    have hb : b = true := h.2
    subst b
    exact ⟨⟨i,⟨k,h.1⟩⟩,rfl⟩

theorem sum_reference {M : Type*} [AddCommMonoid M] [TopologicalSpace M] [T2Space M]
    (ω : Network) (g : Network × Index → M) :
    (∑' j, (reference j).indicator (fun u => g (u,j)) ω) =
      ∑ i : Fin 3, ∑ k : Fin (ω.1 (0,i)).1, g (ω,((i,true),k.val)) := by
  let F := fun j => (reference j).indicator (fun u => g (u,j)) ω
  have hz (j) (hj : j ∉ Set.range (referenceIndex ω)) : F j = 0 :=
    Set.indicator_of_notMem (mt (mem_range_referenceIndex ω j).mpr hj) _
  have h := ((referenceIndex ω).injective.hasSum_iff hz).mp
    (hasSum_fintype (F ∘ referenceIndex ω))
  refine h.tsum_eq.trans ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  have hm : ω ∈ reference ((i,true),k.val) := ⟨k.isLt,rfl⟩
  exact Set.indicator_of_mem hm (fun u => g (u,((i,true),k.val)))

theorem tape_reading_eq_bondExcess (u : LatticeBond → BondTape) (e : LatticeBond) :
    (∑ k, (reading ((u e).2 k) : ℝ)) = bondExcess e (readPair u) := by
  rw [← Int.cast_sum,sum_reading,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  rfl

theorem total_reference (ω : Network) :
    Palm.total reference rootReading ω = excess 0 (readPair ω.1) := by
  rw [Palm.total,sum_reference,excess]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← tape_reading_eq_bondExcess]
  refine Finset.sum_congr rfl fun k _ => ?_
  change (reading (tapeEntry (ω.1 (0,i)) k.val) : ℝ) = _
  rw [tapeEntry,dite_eq_left k.isLt]

theorem reference_mass (μ : Measure Network) :
    (∑' i, μ (reference i)) = ∫⁻ ω, ((∑ i : Fin 3, (ω.1 (0,i)).1 : ℕ) : ℝ≥0∞) ∂μ := by
  have h := Palm.lintegral_measure (μ := μ) measurableSet_reference
    (F := fun _ => (1 : ℝ≥0∞)) measurable_const
  rw [lintegral_const,one_mul,Palm.measure_univ] at h
  refine h.trans (lintegral_congr fun ω => ?_)
  rw [sum_reference ω (fun _ => (1 : ℝ≥0∞))]
  simp

variable {μ : Measure Network} {β : ℝ}

theorem reference_finite
    (hi : ∀ i : Fin 3, Integrable (fun ω : Network => ((ω.1 (0,i)).1 : ℝ)) μ) :
    (∑' i, μ (reference i)) < ∞ := by
  rw [reference_mass]
  have h := (integrable_finsetSum Finset.univ (fun i _ => hi i)).2
  simpa only [HasFiniteIntegral,← Nat.cast_sum,Real.eNorm_natCast] using h

/-- Any numbering with the specified pair of count marginals has finite
expected root count. Pairing choices do not affect this assertion. -/
theorem reference_finite_of_pairLaw (hβ : 0 ≤ β)
    (hp : MeasurePreserving (fun ω : Network => readPair ω.1) μ (pairLaw hβ).toMeasure) :
    (∑' i, μ (reference i)) < ∞ := by
  apply reference_finite
  intro i
  let e : LatticeBond := (0,i)
  have hr := (limitLaw_count .red hβ e).1.comp_fst (limitLaw .blue hβ).toMeasure
  have hb := (limitLaw_count .blue hβ e).1.comp_snd (limitLaw .red hβ).toMeasure
  have h : Integrable (fun p : TwoCounts => (count p.1 e : ℝ) + count p.2 e)
      (pairLaw hβ).toMeasure := hr.add hb
  have hi := hp.integrable_comp_of_integrable h
  simpa only [Function.comp_def,readPair,← Nat.cast_add,readCounts_total] using hi

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
