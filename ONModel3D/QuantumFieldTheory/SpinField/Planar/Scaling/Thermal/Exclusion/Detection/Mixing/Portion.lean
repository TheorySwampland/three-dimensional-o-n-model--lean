module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Resample

/-! A mirror beyond the protected volume cannot distinguish an
inserted wall test from the corresponding portion of the original
positive source. The latter formulation has no wall parameters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed (prediction IsBoundedObservable gibbsAverage gibbsAverage_finite)
open Stress.Fixed.Construction (gibbsAverage_tower)
open Stress.Fixed.Shell (mirror mirror_resample)
open Wall (Observable Pair rim vacuum)
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)

variable {p : Pair} {r h : ℕ} {X W : Observable}

/-- An arbitrary continuous subreading of the positive source. -/
structure Portion (X : Observable) (r : ℕ) (W : Observable) : Prop where
  support : DependsOn W (box r : Set Site)
  nonneg : ∀ σ, 0 ≤ W σ
  le : ∀ σ, W σ ≤ X σ

theorem portion (ha : neighborhood p.A ⊆ box r) (f : Observable)
    (hf : Test (rim p.A : Set Site) f) : Portion p.X r (p.X * f) where
  support := by
    have h₁ : (rim p.A : Set Site) ⊆ box r :=
      Finset.coe_subset.mpr (Finset.sdiff_subset.trans ha)
    have h₂ := Finset.coe_subset.mpr ((subset_neighborhood p.A).trans ha)
    exact fun _ _ he => congrArg₂ (· * ·) (p.near.mono h₂ he) (hf.depends.mono h₁ he)
  nonneg σ := mul_nonneg (p.near_nonneg σ) (hf.mem σ).1
  le σ := mul_le_of_le_one_right (p.near_nonneg σ) (hf.mem σ).2

theorem Portion.difference (hw : Portion X r W) (hx : DependsOn X (box r : Set Site))
    (c : ℝ) : DependsOn (⇑(W - c • X)) (box r : Set Site) :=
  fun _ _ he => congrArg₂ (· - ·) (hw.support he) (congrArg (c * ·) (hx he))

theorem Portion.abs_le (hw : Portion X r W) {c : ℝ} (hc : c ∈ Set.Icc (0:ℝ) 1) (σ) :
    |(W - c • X) σ| ≤ X σ := by
  have hx := (hw.nonneg σ).trans (hw.le σ)
  change |W σ - c * X σ| ≤ X σ
  exact _root_.abs_le.mpr ⟨by linarith only [hw.nonneg σ,mul_le_of_le_one_left hx hc.2],
    (sub_le_self _ (mul_nonneg hc.1 hx)).trans (hw.le σ)⟩

private theorem wall_mul (X f : Observable) (hf : Test (rim p.A : Set Site) f) :
    gibbsAverage p.A (⇑(X*f)) = gibbsAverage p.A X * ⇑f := by
  funext σ
  have he (η : Pattern 2 p.A) : f (fillRegion p.A σ η) = f σ :=
    hf.depends fun _ hx => dite_eq_right (Finset.mem_sdiff.mp hx).2
  change gibbsAverage p.A (⇑(X*f)) σ = gibbsAverage p.A X σ * f σ
  simp only [gibbsAverage_finite (X*f).continuous.measurable,
    gibbsAverage_finite X.continuous.measurable,← integral_patternLaw,
    ContinuousMap.mul_apply,he,integral_mul_const]

theorem remainder_average (ha : neighborhood p.A ⊆ box r)
    (f : Observable) (hf : Test (rim p.A : Set Site) f) (c : ℝ) :
    gibbsAverage (box r) (remainder p f c) =
      gibbsAverage (box r) (⇑(p.X * f - c • p.X)) := by
  have hs := (subset_neighborhood p.A).trans ha
  have h₁ : IsBoundedObservable (remainder p f c) :=
    .of_continuous (remainder p f c).continuous
  have h₂ : IsBoundedObservable (⇑(p.X * f - c • p.X)) :=
    .of_continuous (p.X * f - c • p.X).continuous
  have hp : gibbsAverage p.A p.front = gibbsAverage p.A p.X := by
    change gibbsAverage p.A (Wall.predict p.A p.X) = _
    rw [predict_eq]
    exact gibbsAverage_tower (Finset.Subset.refl p.A)
      (.of_continuous p.X.continuous)
  rw [← gibbsAverage_tower hs h₁,← gibbsAverage_tower hs h₂]
  apply congrArg (gibbsAverage (box r))
  funext σ
  have hg (G : Observable) : gibbsAverage p.A (⇑(G - c • p.X)) σ =
      gibbsAverage p.A G σ - gibbsAverage p.A (⇑(c • p.X)) σ :=
    integral_sub' ((IsBoundedObservable.of_continuous G.continuous).integrable _)
      ((IsBoundedObservable.of_continuous (c • p.X).continuous).integrable _)
  rw [remainder,hg (p.front * f),hg (p.X * f),wall_mul (p := p) p.front f hf,wall_mul (p := p) p.X f hf,hp]

theorem remainder_mirror (ha : neighborhood p.A ⊆ box r) (hh : r < h)
    (f : Observable) (hf : Test (rim p.A : Set Site) f) (c : ℝ) :
    mirror (XY.freeState betaChi) (remainder p f c) h =
      mirror (XY.freeState betaChi) (p.X * f - c • p.X) h := by
  have hd := (portion ha f hf).difference
    (p.near.mono (Finset.coe_subset.mpr ((subset_neighborhood p.A).trans ha))) c
  rw [← mirror_resample free_at_chi hh (.of_continuous (remainder p f c).continuous)
    (remainder_depends ha f hf c),remainder_average ha f hf c]
  exact mirror_resample free_at_chi hh (.of_continuous (p.X * f - c • p.X).continuous) hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing
