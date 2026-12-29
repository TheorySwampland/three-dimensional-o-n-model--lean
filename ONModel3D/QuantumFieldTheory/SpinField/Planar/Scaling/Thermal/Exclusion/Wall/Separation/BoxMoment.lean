module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.RowWall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.WallSource

/-! A signed local insertion and a changing exterior angular test.
Only the response on the retaining layer needs a second moment. -/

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


theorem WeakZero.second (hw : WeakZero h l j W)
    (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop)
    (hm : ∀ i, Measurable (W i)) (hb : ∀ i σ, |W i σ| ≤ 1)
    (hd : ∀ᶠ i in l, DependsOn (W i) (A (j i)))
    (ha : Moving V (Window.mesh h) A)
    (hδ : 0 < δ) (hz : ∀ᶠ n in atTop, ∀ x ∈ A n, ∀ y ∈ B n,
      δ ≤ (Window.mesh h n).val * ‖x-y‖)
    (hr : ∀ᶠ i in l, Resets (C (j i)) (B (j i)) ∧ A (j i) ∩ C (j i) ⊆ B (j i))
    (hu : ∀ᶠ i in l, Measurable (Z i) ∧ Integrable (Z i) vacuum ∧ DependsOn (Z i) (C (j i)))
    {M : ℝ} (he : ∀ᶠ i in l, Integrable (fun σ => predictOld (B (j i)) (Z i) σ ^ 2) vacuum ∧
      (∫ σ, predictOld (B (j i)) (Z i) σ ^ 2 ∂vacuum) ≤ M) :
    Tendsto (fun i => ∫ σ, Z i σ * W i σ ∂vacuum) l (𝓝 0) := by
  have ht := (hw.wall hQ hν hS hj hm hb hd ha hδ hz).sqrt.const_mul (Real.sqrt M)
  rw [Real.sqrt_zero,mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [hd,hr,hu,he] with i hi hri hui hei
  have ht' : TestBound (W i) 1 := ⟨hm i,hb i⟩
  have hp := projected_test (B (j i)) ht'
  have hn : Integrable (fun σ => predictOld (B (j i)) (W i) σ ^ 2) vacuum := by
    simp_rw [sq]
    exact (hp.mul hp).integrable _
  rw [Real.norm_eq_abs,hri.1.projected_pair hri.2 hui.1 hui.2.1 hui.2.2 ht' hi]
  refine (OrderedPhase.Wick.abs_integral_mul_le_sqrt hei.1 hn).trans
    (mul_le_mul (Real.sqrt_le_sqrt hei.2) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _))
  refine integral_mono hn (hp.integrable vacuum).abs fun σ => ?_
  rw [← sq_abs,pow_two]
  exact mul_le_of_le_one_right (abs_nonneg _) (hp.2 σ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
