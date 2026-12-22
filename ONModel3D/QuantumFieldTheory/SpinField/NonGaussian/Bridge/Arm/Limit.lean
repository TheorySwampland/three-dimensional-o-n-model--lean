module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Window

/-!
# An ordinary current from consistent finite arrow windows

Taking all restrictions along the same filter gives projectivity without
a choice of subsequences. Conservation of the prescribed flux is local
and passes to the resulting law one vertex at a time.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm

open Filter MeasureTheory StatisticalMechanics.PhaseDiagram.XY
open StatisticalMechanics.PhaseDiagram.XY.Current
open scoped Topology

/-- Factorial readings on every finite list of distinct lattice arrows. -/
abbrev Table := ∀ {B : Type} [Fintype B], (B ↪ LatticeArrow) → (B → ℕ) → ℝ

variable {ι : Type*}

structure LocalLimit (P : ι → ProbabilityMeasure Counts) (l : Filter ι) (M : Table) : Prop where
  window : ∀ {B : Type} [Fintype B] (j : B ↪ LatticeArrow), WindowLimit P l j (M j)

variable {P : ι → ProbabilityMeasure Counts} {l : Filter ι} [l.NeBot] {M : Table}

namespace LocalLimit

variable {B D : Type} [Fintype B] [Fintype D]

theorem window_map (h : LocalLimit P l M) (j : B ↪ LatticeArrow) (k : D ↪ LatticeArrow)
    (f : (B → ℕ) → (D → ℕ)) (hf : ∀ m, f (sample j m) = sample k m) :
    (h.window j).law.toMeasure.map f = (h.window k).law.toMeasure := by
  ext s hs
  rw [Measure.map_apply (measurable_of_countable f) hs]
  apply (measureReal_eq_measureReal_iff).mp
  have ht := (h.window j).tendsto_law (f ⁻¹' s)
  have he : sample j ⁻¹' (f ⁻¹' s) = sample k ⁻¹' s := by
    ext m
    simp only [Set.mem_preimage, hf]
  rw [he] at ht
  exact tendsto_nhds_unique ht ((h.window k).tendsto_law s)

def marginal (h : LocalLimit P l M) (S : Finset LatticeArrow) : Measure (↥S → ℕ) :=
  (h.window (arrows S)).law.toMeasure

instance marginal_probability (h : LocalLimit P l M) (S : Finset LatticeArrow) :
    IsProbabilityMeasure (h.marginal S) := by
  unfold marginal
  infer_instance

theorem projective (h : LocalLimit P l M) :
    IsProjectiveMeasureFamily (α := fun _ : LatticeArrow => ℕ) h.marginal := by
  intro I J hIJ
  exact (h.window_map (arrows I) (arrows J) (Finset.restrict₂ (π := fun _ => ℕ) hIJ)
    (fun _ => rfl)).symm

/-- The probability measure on all integer multiplicities. -/
def law (h : LocalLimit P l M) : ProbabilityMeasure Counts :=
  ⟨projectiveLimit _ h.projective, inferInstance⟩

theorem isProjectiveLimit (h : LocalLimit P l M) :
    IsProjectiveLimit (α := fun _ : LatticeArrow => ℕ) h.law.toMeasure h.marginal :=
  isProjectiveLimit_projectiveLimit h.projective

theorem law_sample (h : LocalLimit P l M) (j : B ↪ LatticeArrow) :
    h.law.toMeasure.map (sample j) = (h.window j).law.toMeasure := by
  let I := Finset.univ.map j
  let f := fun (k : ↥I → ℕ) (i : B) => k ⟨j i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have he := h.window_map (arrows I) j f (fun _ => rfl)
  change (h.marginal I).map f = _ at he
  rw [← h.isProjectiveLimit I, Measure.map_map (measurable_of_countable f)
    I.measurable_restrict] at he
  exact he

theorem probability (h : LocalLimit P l M) (j : B ↪ LatticeArrow) (k : B → ℕ) :
    h.law.toMeasure.real (observation j k) = atom (M j) k := by
  rw [← (h.window j).singleton k, ← h.law_sample j,
    map_measureReal_apply (measurable_sample j) (measurableSet_singleton k)]
  rfl

theorem integral (h : LocalLimit P l M) (j : B ↪ LatticeArrow) (k : B → ℕ) :
    Integrable (fun m => falling (sample j m) k) h.law.toMeasure ∧
      factorialMoment h.law j k = M j k := by
  have hs := (h.window j).hasSum_factorial k
  have ht : HasSum (fun r => falling r k * h.law.toMeasure.real (observation j r)) (M j k) := by
    simp only [h.probability]
    exact hs
  have hi := integral_sample_of_summable h.law j (fun r => falling_nonneg r k) ht.summable
  exact ⟨hi.1, hi.2.trans ht.tsum_eq⟩

theorem tendsto (h : LocalLimit P l M) (j : B ↪ LatticeArrow) (s : Set (B → ℕ)) :
    Tendsto (fun i => (P i).toMeasure.real (sample j ⁻¹' s)) l
      (𝓝 (h.law.toMeasure.real (sample j ⁻¹' s))) := by
  have ht := (h.window j).tendsto_law s
  rw [← h.law_sample j, map_measureReal_apply (measurable_sample j)
    (Set.to_countable s).measurableSet] at ht
  exact ht

theorem totalVariation (h : LocalLimit P l M) (j : B ↪ LatticeArrow) :
    Tendsto (fun i => ∑' k, |(P i).toMeasure.real (observation j k) -
      h.law.toMeasure.real (observation j k)|) l (𝓝 0) := by
  simp only [h.probability]
  exact (h.window j).totalVariation

theorem unique (h : LocalLimit P l M) {μ : Measure Counts} [IsFiniteMeasure μ]
    (hm : ∀ (S : Finset LatticeArrow) (k : ↥S → ℕ),
      μ.real (observation (arrows S) k) = atom (M (arrows S)) k) :
    μ = h.law.toMeasure := by
  refine IsProjectiveLimit.unique ?_ h.isProjectiveLimit
  intro S
  apply Measure.ext_of_singleton
  intro k
  rw [Measure.map_apply S.measurable_restrict (measurableSet_singleton k)]
  apply (measureReal_eq_measureReal_iff).mp
  exact (hm S k).trans ((h.window (arrows S)).singleton k).symm

theorem local_event (h : LocalLimit P l M) (S : Finset LatticeArrow)
    (s : Set Counts) (hs : ∀ m n : Counts, (∀ a ∈ S, m a = n a) → (m ∈ s ↔ n ∈ s)) :
    Tendsto (fun i => (P i).toMeasure.real s) l (𝓝 (h.law.toMeasure.real s)) := by
  have he : sample (arrows S) ⁻¹' (sample (arrows S) '' s) = s := by
    refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
    rintro n ⟨m, hm, he'⟩
    exact (hs m n (fun a ha => congrFun he' ⟨a,ha⟩)).mp hm
  simpa only [he] using h.tendsto (arrows S) (sample (arrows S) '' s)

/-- The diverging sink may change with the index: only the flux at
each fixed vertex needs to stabilize. -/
theorem flux (h : LocalLimit P l M) (d : Site → ℤ)
    (hd : ∀ x : Site, ∀ᶠ i in l, ∀ᵐ m ∂(P i).toMeasure, divergence m x = d x) :
    ∀ᵐ m ∂h.law.toMeasure, ∀ x : Site, divergence m x = d x := by
  apply ae_all_iff.mpr
  intro x
  let S := incidentBonds {x} ×ˢ (Finset.univ : Finset Bool)
  let s := {m : Counts | ¬divergence m x = d x}
  have hs (m n : Counts) (ha : ∀ a ∈ S, m a = n a) : m ∈ s ↔ n ∈ s := by
    have he := divergence_eq_of_agree x (m := m) (n := n)
      (fun a hmem => ha a (Finset.mem_product.mpr ⟨hmem, Finset.mem_univ _⟩))
    simp only [s, Set.mem_ofPred_eq, he]
  have hz : ∀ᶠ i in l, (P i).toMeasure.real s = 0 :=
    (hd x).mono fun _ hi => (measureReal_eq_zero_iff).mpr (ae_iff.mp hi)
  exact ae_iff.mpr ((measureReal_eq_zero_iff).mp
    (tendsto_nhds_unique_of_eventuallyEq (h.local_event S s hs) tendsto_const_nhds hz))

end LocalLimit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm
end
