module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.WallTail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.RowWall

/-! A bounded angular reading outside the larger rectangular hole
vanishes against any integrable interior source whose prediction on
the smaller rim has uniformly small first-moment tails. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical BoundedContinuousFunction
open QFTInfra.Foundation Recovery
open Recovery.Block (Generates)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ}
  {h : Realizes ν S p u Q} {D H : ι → Set Site} {W X : ι → Reading}
  {V : Set (Point 2)} {A B C : ℕ → Set Site} {δ : ℝ} {Z : ι → Reading}
open Block.Unit (Moving)
open Stress.Fixed.Gap.Report renaming Test → TestBound



variable {K : ℕ → Finset Site}

theorem WeakZero.exterior (hw : WeakZero h l j W)
    (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop)
    (hm : ∀ i, Measurable (W i)) (hb : ∀ i σ, |W i σ| ≤ 1)
    (hd : ∀ᶠ i in l, DependsOn (W i) (A (j i))ᶜ)
    (ha : Moving V (Window.mesh h) (fun n => (A n)ᶜ))
    (hδ : 0 < δ) (hz : ∀ᶠ n in atTop, ∀ x ∈ (A n)ᶜ, ∀ y ∈ B n,
      δ ≤ (Window.mesh h n).val * ‖x-y‖)
    (hk : ∀ᶠ n in atTop, (K n : Set Site) ⊆ A n ∧ (rim (K n) : Set Site) ⊆ B n)
    (hu : ∀ᶠ i in l, Measurable (Z i) ∧ Integrable (Z i) vacuum ∧
      DependsOn (Z i) (K (j i) : Set Site))
    (he : ∀ ε > (0:ℝ), ∃ M ≥ (0:ℝ), ∀ᶠ i in l,
      (∫ σ, (|predictOld (rim (K (j i))) (Z i) σ| - M)⁺ ∂vacuum) < ε) :
    Tendsto (fun i => ∫ σ, Z i σ * W i σ ∂vacuum) l (𝓝 0) := by
  have hg : ∀ᶠ n in atTop, ∀ x ∈ (A n)ᶜ, ∀ y ∈ rim (K n),
      δ ≤ (Window.mesh h n).val * ‖x-y‖ :=
    (hz.and hk).mono fun _ hi x hx y hy => hi.1 x hx y (hi.2.2 hy)
  refine Resets.by_tail (R := fun i => (K (j i) : Set Site))
    (hw.wall hQ hν hS hj hm hb hd ha hδ hg) (fun i => ⟨hm i,hb i⟩) hd ?_ hu he
  exact (hj.eventually hk).mono fun i hi =>
    ⟨Resets.finite _,fun _ hx => (hx.1 (hi.1 hx.2)).elim⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
