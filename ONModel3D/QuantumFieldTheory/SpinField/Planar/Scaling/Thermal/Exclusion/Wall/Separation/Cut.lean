module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Contest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Detect

/-! One fixed finite separation. The local angular label lives on
a thin patch. Its magnetic approximations and those of the prediction
may use two different three-dimensional neighborhoods. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open MeasureTheory Filter Critical Uniqueness

variable {ι Γ : Type*} [AddCommGroup Γ] [Countable Γ]
  [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {U : Ultrafilter ι} {j : ι → ℕ} {t : ℝ}
  {χ : Γ} {P : ι → Γ → Pair} {A : ι → Finset Site} {l : Filter ι}

/-- W is the full observed wall. H is its retained part, J the control
ring and B the patch containing the old and new angular label. -/
structure Cut (l : Filter ι) (A : ι → Finset Site) where
  W : ι → Set Site
  H : ι → Set Site
  J : ι → Set Site
  B : ι → Set Site
  D : ι → Set Site
  R : ι → Set Site
  ring : ∀ i, J i ⊆ H i
  keep : ∀ i, H i ⊆ W i
  patch : ∀ i, B i ⊆ W i
  left : ∀ i, B i ⊆ D i
  right : ∀ i, H i ⊆ R i
  overlap : ∀ᶠ i in l, B i ∩ H i ⊆ J i
  layer : ∀ᶠ i in l, (rim (A i) : Set Site) ⊆ W i

namespace Cut

variable (c : Cut l A)

/-- The magnetic input involves only single events and predictions
of fixed magnetic readings, all in the original vacuum. -/
structure Local (h : Realizes ν S p u Q) (j : ι → ℕ) (t : ℝ) (L : ι → Spin → Γ) : Prop where
  measurable : ∀ i, Measurable (L i)
  support : ∀ i, DependsOn (L i) (c.B i)
  tight : Tight l L
  event : ∀ k, Strong h l j t c.D (entry L k)
  prediction : Recovers h l j t c.H c.R

/-- One comparison for every branch. Only the two selected measures
need a comparison in the opposite direction. -/
structure Measures (P : ι → Γ → Pair) (χ : Γ) (L : ι → Spin → Γ) : Prop where
  branch : ∀ k, Dominates l c.W (fun i => (fieldMeasure (P i k)).toMeasure)
    (fun i => Chamber.branch (c.H i) (c.J i) (L i) k)
  ordinary : Dominates l c.W (fun i => replaced (c.H i) (c.J i)) (fun _ => vacuum)
  charged : Dominates l c.W (fun i => replaced (c.H i) (c.J i))
    (fun i => (fieldMeasure (P i χ)).toMeasure)
  left : Dominates l c.D (fun _ => vacuum) (fun i => (fieldMeasure (P i χ)).toMeasure)
  right : Dominates l c.R (fun _ => vacuum) (fun i => (fieldMeasure (P i χ)).toMeasure)

variable {c} {L : ι → Spin → Γ}

omit [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ] in
theorem Measures.of_marginal
    (hB : ∀ k, Dominates l c.W (fun i => (fieldMeasure (P i k)).toMeasure)
      (fun i => Chamber.branch (c.H i) (c.J i) (L i) k))
    (h₀ : Dominates l c.W (fun i => replaced (c.H i) (c.J i)) (fun _ => vacuum))
    (hχ : Dominates l c.W (fun i => replaced (c.H i) (c.J i))
      (fun i => (fieldMeasure (P i χ)).toMeasure))
    (hD : ∀ᶠ i in l, c.D i ⊆ c.W i ∧ c.D i ∩ c.H i ⊆ c.J i)
    (hR : ∀ᶠ i in l, c.R i ⊆ c.H i) :
    c.Measures P χ L :=
  ⟨hB,h₀,hχ,hχ.marginal (hD.mono fun _ hi => ⟨hi.1,.inr hi.2⟩),
    hχ.marginal (hR.mono fun i hi => ⟨hi.trans (c.keep i),.inl hi⟩)⟩

theorem clear {c : Cut (U : Filter ι) A} {h : Realizes ν S p u Q}
    (hS : IsRawField S) (hχ : χ ≠ 0) (hc : Contest (U : Filter ι) P χ A)
    (ha : c.Local h j t L) (hb : c.Measures P χ L) :
    Clear h (U : Filter ι) j (fun i => P i χ) t := by
  have ht := ha.tight.change ha.measurable ha.support c.overlap
  obtain ⟨h₀,h₁⟩ := hc.compete ht c.layer hb.branch
  exact ha.tight.detect h hS hχ c.ring c.keep c.right ha.measurable
    (fun i => (ha.support i).mono (c.left i)) (fun i => (ha.support i).mono (c.patch i))
    ha.event ha.prediction hb.left hb.right hb.ordinary hb.charged h₀ h₁

end Cut
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
end
