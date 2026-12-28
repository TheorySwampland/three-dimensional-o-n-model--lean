module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Trial

/-! Data for comparing the entire plane and one side of the
distant table. Both comparisons use the original pair laws. The
physical sector information consists of product limits and a
continuum null-set implication. -/

@[expose] public section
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
  {P : ι → Γ → Pair} {axis : ι → Fin 3} {level : ι → ℤ}

structure OneCut (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ) (t : ℝ)
    (hS : IsRawField S) (D H J : ι → Set Site) (P : ι → Γ → Pair)
    (Ω : Type*) [MeasurableSpace Ω] where
  L : ι → Set Site
  B : ι → Set Site
  K : ι → Set Site
  R : ι → Set Site
  layer : ∀ᶠ i in l, Layer (D i) (L i) (B i) (H i) (J i) (K i)
  ring : Recovers h l j t J R
  trial : ∀ k, Trial h l j t L B K D (fun i => P i k)
  direct : ∀ k, Dominates l D (fun i => replaced (H i) (J i))
    (fun i => (inserted P i k).toMeasure)
  base : ProbabilityMeasure Ω
  sector : Γ → ProbabilityMeasure Ω
  face : Ω → Channel h l j t L → ℝ
  measurable : Measurable face
  products : Shared h l j (complete h l j t hS L) B (fun i => replaced (H i) (J i))
    (inserted P) base.toMeasure sector face
  cover : ∀ E, MeasurableSet E → (∀ k, (sector k).toMeasure E = 0) → base.toMeasure E = 0

variable {hS : IsRawField S}

theorem OneCut.compare [l.NeBot] (d : OneCut h l j t hS D H J P Ω)
    (hp : Opposite l axis level P) (hw : ∀ k, 0 < w.toMeasure.real {k}) :
    Mutual l D (fun i => mix w (inserted P i)) (fun i => replaced (H i) (J i)) := by
  refine Shared.compare_reported hS d.products d.measurable hw d.cover d.ring d.layer
    hp.zero (fun k => ?_) d.direct
  obtain ⟨b,hb,he⟩ := hp.mass k
  exact (d.trial k).reported (he.mono fun _ hi => hb.trans_le hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
