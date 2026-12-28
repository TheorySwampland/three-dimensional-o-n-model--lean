module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Reported
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Narrow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Branching

/-! A criterion for one side of the actual cut. The comparison
to the smaller redraw is used in the forward direction only.
The reverse direction follows from the continuum sector cover. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ} {t : ℝ}
  {h : Realizes ν S p u Q}
  {I : Type*} {g : Sheet h l j t I} {B D L : ι → Set Site}
  {ρ η ζ : ι → Measure Spin} {X Y m n : ι → Reading} {a b : ℝ}
  {H J K : ι → Set Site}
  {Γ : Type*} [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [Zero Γ]
  {w : ProbabilityMeasure Γ} {V : ι → Γ → ProbabilityMeasure Spin}
  {Ω : Type*} [MeasurableSpace Ω] {M : ProbabilityMeasure Ω} {A : Γ → ProbabilityMeasure Ω}
  {x : Ω → Channel h l j t L → ℝ} {R : ι → Set Site}

omit [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ] in
theorem Reported.shrink (hS : IsRawField S) (hp : Recovers h l j t J R)
    (hr : ∀ᶠ i in l, Layer (D i) (L i) (B i) (H i) (J i) (K i))
    (h₀ : ∀ i, (V i 0).toMeasure = vacuum)
    (hu : ∀ k, Reported h l j t L B K D (fun i => (V i k).toMeasure))
    (hd : ∀ k, Dominates l D (fun i => replaced (H i) (J i))
      (fun i => (V i k).toMeasure)) :
    ∀ k, StepDensity h l j (complete h l j t hS L) B D (fun i => replaced (H i) (J i))
      (fun i => (V i k).toMeasure) := by
  have hb (k) : Dominates l B (fun _ => vacuum) (fun i => (V i k).toMeasure) :=
    (hd k).marginal (hr.mono fun _ hi => ⟨hi.remote,.inl hi.retain⟩)
  have he (k) := (hu k).density hS hr (hb k)
  have hz := (he 0).redraw hS (complete_on hS)
    (hp.predicts hS (hr.mono fun _ hi => hi.core)) hr
  simp only [h₀] at hz
  exact fun k => (he k).rebase hz (hd k)

theorem Shared.compare_reported [l.NeBot] (hS : IsRawField S)
    (hs : Shared h l j (complete h l j t hS L) B (fun i => replaced (H i) (J i))
      V M.toMeasure A x)
    (hx : Measurable x) (hw : ∀ k, 0 < w.toMeasure.real {k})
    (hc : ∀ E, MeasurableSet E → (∀ k, (A k).toMeasure E = 0) → M.toMeasure E = 0)
    (hp : Recovers h l j t J R)
    (hr : ∀ᶠ i in l, Layer (D i) (L i) (B i) (H i) (J i) (K i))
    (h₀ : ∀ i, (V i 0).toMeasure = vacuum)
    (hu : ∀ k, Reported h l j t L B K D (fun i => (V i k).toMeasure))
    (hd : ∀ k, Dominates l D (fun i => replaced (H i) (J i))
      (fun i => (V i k).toMeasure)) :
    Mutual l D (fun i => mix w (V i)) (fun i => replaced (H i) (J i)) :=
  hs.compare hS hx hw hc (Reported.shrink hS hp hr h₀ hu hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
