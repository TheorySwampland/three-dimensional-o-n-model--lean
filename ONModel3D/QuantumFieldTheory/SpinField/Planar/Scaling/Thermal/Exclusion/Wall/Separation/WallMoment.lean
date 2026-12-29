module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.ZeroProjection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.RedrawIntegral
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair

/-! The Markov wall replaces the distant angular reading by its
vacuum prediction. A second moment bound on the inner prediction
then suffices for all bounded exterior tests of weak limit zero. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open scoped Topology
open Stress.Fixed.Gap.Report renaming Test → TestBound

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ}
  {h : Realizes ν S p u Q} {D A H : ι → Set Site} {W X : ι → Reading}

theorem Resets.projected_pair {A D H : Set Site} {X W : Reading} (hr : Resets A H)
    (hd : D ∩ A ⊆ H) (hx : Measurable X) (hi : Integrable X vacuum)
    (ha : DependsOn X A) (hw : TestBound W 1) (hb : DependsOn W D) :
    (∫ σ, X σ * W σ ∂vacuum) =
      ∫ σ, predictOld H X σ * predictOld H W σ ∂vacuum := by
  have hs (Y : Reading) (hy : TestBound Y 1) : Integrable (X * Y) vacuum :=
    hi.mul_bdd hy.1.aestronglyMeasurable (c := 1) (.of_forall fun σ =>
      (Real.norm_eq_abs _).trans_le (hy.2 σ))
  have hp := projected_test H hw
  exact (hr.pair hd hx hw.1 ha hb (hs W hw)).trans
    (projected_integral hi hp.1 (predictOld_on ..) (hs _ hp))

theorem Screen.second (hs : Screen h l j D H) (hS : IsRawField S)
    (hm : ∀ i, Measurable (W i)) (hb : ∀ i σ, |W i σ| ≤ 1)
    (hd : ∀ᶠ i in l, DependsOn (W i) (D i)) (hw : WeakZero h l j W)
    {C : ℝ} (hr : ∀ᶠ i in l, Resets (A i) (H i) ∧ D i ∩ A i ⊆ H i)
    (hx : ∀ᶠ i in l, Measurable (X i) ∧ Integrable (X i) vacuum ∧ DependsOn (X i) (A i))
    (hz : ∀ᶠ i in l, Integrable (fun σ => predictOld (H i) (X i) σ ^ 2) vacuum ∧
      (∫ σ, predictOld (H i) (X i) σ ^ 2 ∂vacuum) ≤ C) :
    Tendsto (fun i => ∫ σ, X i σ * W i σ ∂vacuum) l (𝓝 0) := by
  have ht := (hs.project hS hm hb hd hw).sqrt.const_mul (Real.sqrt C)
  rw [Real.sqrt_zero,mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [hd,hr,hx,hz] with i hi hu hv he
  have hw' : TestBound (W i) 1 := ⟨hm i,hb i⟩
  have hp := projected_test (H i) hw'
  have hn : Integrable (fun σ => predictOld (H i) (W i) σ ^ 2) vacuum := by
    simp_rw [sq]
    exact (hp.mul hp).integrable _
  rw [Real.norm_eq_abs,hu.1.projected_pair hu.2 hv.1 hv.2.1 hv.2.2 hw' hi]
  refine (OrderedPhase.Wick.abs_integral_mul_le_sqrt he.1 hn).trans
    (mul_le_mul (Real.sqrt_le_sqrt he.2) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _))
  refine integral_mono hn (hp.integrable vacuum).abs fun σ => ?_
  rw [← sq_abs,pow_two]
  exact mul_le_of_le_one_right (abs_nonneg _) (hp.2 σ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
