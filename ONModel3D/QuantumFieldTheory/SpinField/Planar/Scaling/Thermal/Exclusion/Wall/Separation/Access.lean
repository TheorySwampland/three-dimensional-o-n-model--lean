module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Table

/-! Local access to a single magnetic event at a prescribed accuracy.
The angular approximants need not give a partition, nor need they
work at other accuracies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι Γ I : Type*} [Countable Γ] [MeasurableSpace Γ]
  [MeasurableSingletonClass Γ] {l : Filter ι} {j : ι → ℕ} {t : ℝ} {B D : ι → Set Site}
  {h : Realizes ν S p u Q} {g : I → Annulus t} {b : (I → ℝ) → Γ} {L : ι → Spin → Γ}

def chargeCost (μ : Measure (I → ℝ)) (b : (I → ℝ) → Γ) (k : Γ) (F : Decision I) :=
  F.cost (μ.restrict {x | b x = k}ᶜ) (μ.restrict {x | b x = k})

def Access (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ)
    (B : ι → Set Site) (g : I → Annulus t) (b : (I → ℝ) → Γ) : Prop :=
  ∀ k, ∀ ε > (0:ℝ), ∃ (F : Decision I) (Y : ι → Reading),
    chargeCost (record g Q) b k F < ε ∧
    (∀ i, Valid (Y i)) ∧ (∀ i, DependsOn (Y i) (B i)) ∧
    ∀ᶠ i in l, loss vacuum ((F.pull g).lattice h (j i)) (Y i) < ε

omit [Countable Γ] in
theorem Supported.access (hs : Supported h l j B g)
    (hS : IsRawField S) (hb : Measurable b) : Access h l j B g b := by
  intro k ε hε
  obtain ⟨F,hF⟩ := Decision.event (μ := record g Q) (hb (measurableSet_singleton k)) hε
  let X := fun i => (F.pull g).lattice h (j i)
  let Y := fun i => if DependsOn (X i) (B i) then X i else (0 : Reading)
  refine ⟨F,Y,hF,fun i => ?_,fun i => ?_,?_⟩
  · unfold Y
    split
    · exact lattice_valid h hS _ _
    exact ⟨measurable_const,fun _ => ⟨le_rfl,zero_le_one⟩⟩
  · unfold Y
    split
    · assumption
    exact fun _ _ _ => rfl
  filter_upwards [hs.decision F] with i hi
  change loss vacuum (X i) (Y i) < ε
  have he : Y i = X i := ite_eq_left hi
  simpa [he,loss] using hε

omit [MeasurableSpace Γ] [MeasurableSingletonClass Γ] in
theorem large_roster (μ : Measure (I → ℝ)) [IsProbabilityMeasure μ]
    (b : (I → ℝ) → Γ) (r : Finset Γ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : Finset Γ, r ⊆ s ∧ s.Nonempty ∧ 1 - μ.real (b ⁻¹' (s : Set Γ)) < δ := by
  let A := fun s : Finset Γ => b ⁻¹' (s : Set Γ)
  have hm : Monotone A := fun _ _ h => Set.preimage_mono (Finset.coe_subset.mpr h)
  have ha : (⋃ s, A s) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨{b x},?_⟩
    exact Finset.mem_singleton_self _
  have ht : Tendsto (fun s => μ.real (A s)) atTop (𝓝 1) := by
    have hp := tendsto_measure_iUnion_atTop (μ := μ) hm
    rw [ha,measure_univ] at hp
    simpa only [ENNReal.toReal_one,Function.comp_def,Measure.real] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hp
  obtain ⟨s,h₁,h₂⟩ := ((eventually_ge_atTop (insert (b 0) r)).and
    (ht.eventually_const_lt (sub_lt_self (1:ℝ) hδ))).exists
  refine ⟨s,(Finset.subset_insert ..).trans h₁,
    ⟨_,h₁ (Finset.mem_insert_self ..)⟩,?_⟩
  change 1 - μ.real (A s) < δ
  linarith only [h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
end
