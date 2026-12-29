module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.WallSource
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Square

/-! A finite local deletion test on a hole. Its prediction is taken
on the first exterior layer. Absolute continuity on that layer
can be obtained on a remote patch and continued in point position. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open scoped Topology
open Stress.Fixed.Gap.Report renaming Test → TestBound

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ}
  {h : Realizes ν S p u Q} {D A H : ι → Set Site} {W X : ι → Reading}

variable {I : Type*} {t : ℝ} {g : Sheet h l j t I} {P : ι → Pair}
  {F : ι → Finset Site}

theorem Screen.on_rim (hs : Screen h l j D (fun i => (rim (F i) : Set Site)))
    (hS : IsRawField S) (hg : g.On (fun i => (F i : Set Site)ᶜ))
    (hd : ∀ᶠ i in l, D i ⊆ (F i : Set Site))
    (hp : ∀ᶠ i in l, DependsOn (P i).source (F i : Set Site)ᶜ)
    {m : ℝ} (hm : 0 < m) (hv : ∀ᶠ i in l, m ≤ ((fieldMeasure (P i)).mass : ℝ))
    (he : Dominates l (fun i => (rim (F i) : Set Site)) (fun _ => vacuum)
      (fun i => (fieldMeasure (P i)).toMeasure)) :
    Discards h l j g D (fun i => (normalizedLaw (fieldMeasure (P i))).toMeasure) :=
  hs.discards hS hg (hd.mono fun i hi =>
    ⟨(Resets.finite (F i)).complement,fun _ hx => (hx.2 (hi hx.1)).elim⟩)
    ((hp.and hv).mono fun _ hi => ⟨hi.1,hm.trans_le hi.2⟩) (he.normalize hm hv)

theorem Screen.interior (hs : Screen h l j D (fun i => (rim (F i) : Set Site)))
    (hS : IsRawField S) (hg : g.On (fun i => (F i : Set Site)ᶜ))
    (hd : ∀ᶠ i in l, D i ⊆ (F i : Set Site))
    (hp : ∀ᶠ i in l, DependsOn (P i).source (F i : Set Site)ᶜ)
    {m : ℝ} (hm : 0 < m) (hv : ∀ᶠ i in l, m ≤ ((fieldMeasure (P i)).mass : ℝ))
    {N : ι → ℕ} (hn : Tendsto N l atTop)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {x₀ x : E} {V : E → ι → Pair}
    (hk : IsPreconnected K) (h₀ : K ∈ 𝓝 x₀) (hx : x ∈ K) (hu : V x = P)
    (hb : ∀ᶠ y in 𝓝 x₀, ∃ (r : ι → ℕ) (B : ℝ), Tendsto r l atTop ∧ 0 < B ∧
      ∀ᶠ i in l, Separated (V y i) (rim (F i)) (r i) B)
    (ha : ∀ U : Ultrafilter ι, (U : Filter ι) ≤ l → ∀ Z : ι → Reading,
      (∀ i, Valid (Z i)) → (∀ i, DependsOn (Z i) (rim (F i))) →
      ∃ f : E → ℝ, AnalyticOnNhd ℝ f K ∧ ∀ y ∈ K,
        Tendsto (fun i => ∫ σ, Z i σ ∂(fieldMeasure (V y i)).toMeasure)
          (U : Filter ι) (𝓝 (f y))) :
    Discards h l j g D (fun i => (normalizedLaw (fieldMeasure (P i))).toMeasure) := by
  apply hs.on_rim hS hg hd hp hm hv
  rw [← hu]
  refine Dominates.along (V := fun y i => (fieldMeasure (V y i)).toMeasure) hn hk h₀ hx ?_ ha
  filter_upwards [hb] with y hy
  obtain ⟨r,B,hr,hB,hz⟩ := hy
  exact Dominates.of_boxes Current.bounded_twist hr hB hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
