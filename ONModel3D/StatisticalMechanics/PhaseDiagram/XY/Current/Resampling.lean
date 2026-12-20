module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.BlockValidKernel
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyFlip
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.ExteriorSupport
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Packing
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.PackingWindow

/-! Identify the local conditional kernels of both stationary network
laws. For every fixed window the reference law splits over disjoint
translates of its interior. Its relative entropy cost is bounded by a
surface term, whereas the number of translates grows as the volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open Filter MeasureTheory
open scoped Topology ENNReal

open ProbabilityTheory InformationTheory

variable {β : ℝ} {S Λ U : Finset Site} {n : ℕ}

/-- Each observed window contributes one copy of the same conditional
relative entropy. The measured law need not split over the blocks. -/
theorem Placement.window_entropy_le (hβ : 0 < β) {μ : Measure Network} [IsFiniteMeasure μ]
    (ht : ∀ a, MeasurePreserving (shiftNetwork a) μ μ)
    {F : Finset (ExteriorIndex S)} (hF : interfaceFields S ⊆ F)
    (P : Placement Λ U (windowSites F) n) (h : incidentBonds U ⊆ internalBonds Λ) :
    (n : ℝ≥0∞) * localKL (μ.map (readWindow F))
        ((localKernel hβ S).comap (windowInterface hF) (measurable_windowInterface hF)) ≤
      klDiv (μ.map (readRegion Λ U)) (referenceLaw hβ.le h).toMeasure := by
  let d := P.split (subset_windowSites F)
  let g := P.exteriorProjection F
  let K := (localKernel hβ S).comap (windowInterface hF) (measurable_windowInterface hF)
  let R := μ.map (readRegion Λ U)
  let Q := (referenceLaw hβ.le h).toMeasure
  have : Countable (P.Outer (subset_windowSites F)) := P.countable_outer _
  have : Countable (P.Outer (subset_windowSites F) × (Fin n → Region S S)) := P.countable_split _
  let : Nonempty (Region S S) := ⟨emptyRegion S⟩
  have hd := measurable_of_countable (d : Region Λ U → _)
  refine (mul_localKL_le (R.map d) (Q.map d) K g (μ.map (readWindow F)) ?_ ?_).trans
    (klDiv_map_le R Q hd)
  · intro x y
    exact P.referenceLaw_factor (subset_windowSites F)
      (neighborhood_subset_windowSites F) h hβ x y
  · intro i
    rw [Measure.map_map (measurable_of_countable _) hd]
    exact P.project_readWindow_map F i (ht _)

/-- The law in a fixed window agrees with resampling the interior after
retaining its interface. No choice of an interior or an exterior volume
is allowed to change the kernel. -/
theorem window_entropy_zero (hβ : 0 < β) {μ : Measure Network} [IsFiniteMeasure μ]
    (ht : ∀ a, MeasurePreserving (shiftNetwork a) μ μ) (C : ℝ)
    (hb : ∀ (Λ U : Finset Site) (h : incidentBonds U ⊆ internalBonds Λ),
      klDiv (μ.map (readRegion Λ U)) (referenceLaw hβ.le h).toMeasure ≤
        ENNReal.ofReal (C * (Λ \ U).card))
    (S : Finset Site) (F : Finset (ExteriorIndex S)) (hF : interfaceFields S ⊆ F) :
    localKL (μ.map (readWindow F))
      ((localKernel hβ S).comap (windowInterface hF) (measurable_windowInterface hF)) = 0 := by
  let p := packing (windowSites F)
  let P (i : ℕ) : Placement (p.outer i) (p.inner i) (windowSites F) (p.count i) :=
    ⟨p.shift i,p.inner_subset i,p.window i,p.separated i⟩
  refine localKL_eq_zero_of_boundary (l := atTop) (n := p.count)
    (u := fun i => C * (p.outer i \ p.inner i).card)
    (Eventually.of_forall p.positive) ?_ ?_
  · exact Eventually.of_forall fun i =>
      ((P i).window_entropy_le hβ ht hF (p.interior i)).trans (hb _ _ (p.interior i))
  · simpa only [mul_div_assoc,mul_zero] using p.ratio.const_mul C

theorem networkLaw_window (hβ : 0 < β)
    (S : Finset Site) (F : Finset (ExteriorIndex S)) (hF : interfaceFields S ⊆ F) :
    localKL ((networkLaw hβ.le).toMeasure.map (readWindow F))
      ((localKernel hβ S).comap (windowInterface hF) (measurable_windowInterface hF)) = 0 :=
  window_entropy_zero hβ (networkLaw_stationary hβ.le) (24 * β)
    (fun _ _ h => klDiv_networkLaw_le hβ.le h) S F hF

theorem flippedLaw_window (hβ : 0 < β)
    (S : Finset Site) (F : Finset (ExteriorIndex S)) (hF : interfaceFields S ⊆ F) :
    localKL ((flippedLaw hβ.le).toMeasure.map (readWindow F))
      ((localKernel hβ S).comap (windowInterface hF) (measurable_windowInterface hF)) = 0 :=
  window_entropy_zero hβ (flippedLaw_stationary hβ.le) (24 * β + 12 * β * Real.log 2)
    (fun _ _ h => klDiv_flippedLaw_le hβ.le h) S F hF

theorem networkLaw_resampling (hβ : 0 < β) (S : Finset Site) :
    (networkLaw hβ.le).toMeasure.map (splitNetwork S) =
      (networkLaw hβ.le).toMeasure.map (readExterior S) ⊗ₘ exteriorKernel hβ S :=
  splitNetwork_eq_compProd hβ _ S (networkLaw_window hβ S)

theorem flippedLaw_resampling (hβ : 0 < β) (S : Finset Site) :
    (flippedLaw hβ.le).toMeasure.map (splitNetwork S) =
      (flippedLaw hβ.le).toMeasure.map (readExterior S) ⊗ₘ exteriorKernel hβ S :=
  splitNetwork_eq_compProd hβ _ S (flippedLaw_window hβ S)

theorem networkLaw_replacements (hβ : 0 < β) {A : Network → Prop}
    (hA : ∀ᵐ ω ∂(networkLaw hβ.le).toMeasure, A ω) :
    ∀ᵐ ω ∂(networkLaw hβ.le).toMeasure, ∀ η, IsReplacement ω η → A η :=
  ae_replacements_of_windows hβ _ (networkLaw_window hβ) hA

theorem flippedLaw_replacements (hβ : 0 < β) {A : Network → Prop}
    (hA : ∀ᵐ ω ∂(flippedLaw hβ.le).toMeasure, A ω) :
    ∀ᵐ ω ∂(flippedLaw hβ.le).toMeasure, ∀ η, IsReplacement ω η → A η :=
  ae_replacements_of_windows hβ _ (flippedLaw_window hβ) hA

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
