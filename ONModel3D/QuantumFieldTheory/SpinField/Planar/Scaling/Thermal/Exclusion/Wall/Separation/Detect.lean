module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Code
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Cross

/-! Detect a single nonzero charge with countably many possible
competitors. The vacuum and the charged experiment can use different
rejection events. Both predict the same original local label. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open MeasureTheory Filter Critical Uniqueness
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι Γ : Type*} [AddCommGroup Γ] [Countable Γ]
  [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
  {U : Ultrafilter ι} {j : ι → ℕ} {t : ℝ} {χ : Γ}
  {D H J R W : ι → Set Site} {L : ι → Spin → Γ} {P : ι → Pair}

/-- A local magnetic representative is needed only for each single
label in the vacuum. No approximation under a charged law is assumed. -/
theorem Tight.detect (ha : Tight (U : Filter ι) L)
    (h : Realizes ν S p u Q) (hS : IsRawField S) (hχ : χ ≠ 0)
    (hj : ∀ i, J i ⊆ H i) (hw : ∀ i, H i ⊆ W i) (hr : ∀ i, H i ⊆ R i)
    (hl : ∀ i, Measurable (L i))
    (hd : ∀ i, DependsOn (L i) (D i)) (hlw : ∀ i, DependsOn (L i) (W i))
    (hs : ∀ k, Strong h (U : Filter ι) j t D (entry L k))
    (ht : Recovers h (U : Filter ι) j t H R)
    (hD : Dominates (U : Filter ι) D (fun _ => vacuum)
      (fun i => (fieldMeasure (P i)).toMeasure))
    (hR : Dominates (U : Filter ι) R (fun _ => vacuum)
      (fun i => (fieldMeasure (P i)).toMeasure))
    (hu : Dominates (U : Filter ι) W (fun i => replaced (H i) (J i)) (fun _ => vacuum))
    (hv : Dominates (U : Filter ι) W (fun i => replaced (H i) (J i))
      (fun i => (fieldMeasure (P i)).toMeasure))
    (h₀ : Match (U : Filter ι) W H J L (fun _ => vacuum) 0)
    (h₁ : Match (U : Filter ι) W H J L (fun i => (fieldMeasure (P i)).toMeasure) χ) :
    Clear h (U : Filter ι) j P t := by
  obtain ⟨f,hf,hgap⟩ := colour hχ
  have hx (i) : Valid (f ∘ L i) :=
    ⟨(measurable_of_countable f).comp (hl i),fun _ => hf _⟩
  have hy (i) : Valid (fun σ => f (L i σ - χ)) :=
    ⟨(measurable_of_countable (fun x => f (x - χ))).comp (hl i),fun _ => hf _⟩
  have he := h₀.predict hj hw hl hlw hu hf
  simp only [sub_zero] at he
  exact clear h hS (by norm_num : (0:ℝ) < 1/2) hx
    (fun i => predictOld_valid (H i) (hx i)) hy (fun i σ => hgap (L i σ))
    (fun i _ _ he => congrArg f (hd i he)) (fun i => predictOld_on (H i) _) hr
    (ha.code hl hS hs hf) (ht.weak hS) hD hR he (h₁.predict hj hw hl hlw hv hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
