module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Screen

/-! Predict the exterior test on the retaining wall. Its first
absolute moment and second moment vanish, so no truncation of an
unbounded interior insertion is needed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical BoundedContinuousFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ} {t : ℝ}
  {h : Realizes ν S p u Q}
  {X Y : ι → Reading} {U : Ultrafilter ι}
  {Ω : Type*} [MeasurableSpace Ω] {M : ProbabilityMeasure Ω}
  {z : Ω → Field 2} {m : Ω → ℝ} {y : Field 2 → ℝ} {D : ι → Set Site}
  {I : Type*} {g : Sheet h l j t I} {x : Ω → I → ℝ}
  {L B H J R : ι → Set Site} {ρ : ι → Measure Spin}
  {W : ι → Reading}
open StatisticalMechanics
open CenterPlane (observed observed_le measurable_observed)
open Stress.Fixed.Gap.Report renaming Test → TestBound

theorem projected_test {X : Reading} {K : ℝ} (A : Set Site) (hx : TestBound X K) :
    TestBound (predictOld A X) K :=
  ⟨hx.1.stronglyMeasurable.integral_kernel.measurable,fun σ => hx.mean (redraw A σ)⟩

theorem projected_integral {X Y : Reading} {A : Set Site}
    (hx : Integrable X vacuum) (hy : Measurable Y) (hd : DependsOn Y A)
    (hi : Integrable (X * Y) vacuum) :
    (∫ σ, X σ * Y σ ∂vacuum) = ∫ σ, predictOld A X σ * Y σ ∂vacuum := by
  rw [Stiffness.Markov.integral_mul_condExp hx (measurable_observed hy hd).stronglyMeasurable hi]
  have he : vacuum[X | observed 2 A] =ᵐ[vacuum] predictOld A X :=
    ProbabilityTheory.condExp_ae_eq_integral_condExpKernel (observed_le _ _) hx
  exact integral_congr_ae (he.mono fun _ h => congrArg (· * _) h)

theorem Screen.project (hs : Screen h l j D H) (hS : IsRawField S)
    (hm : ∀ i, Measurable (W i)) (hb : ∀ i σ, |W i σ| ≤ 1)
    (hd : ∀ᶠ i in l, DependsOn (W i) (D i)) (hw : WeakZero h l j W) :
    Tendsto (fun i => ∫ σ, |predictOld (H i) (W i) σ| ∂vacuum) l (𝓝 0) := by
  let P i := predictOld (H i) (W i)
  let T (i : ι) : Reading := fun σ => if 0 ≤ P i σ then 1 else -1
  have hv (i) : TestBound (W i) 1 := ⟨hm i,hb i⟩
  have ht (i) : TestBound (T i) 1 := by
    refine ⟨Measurable.ite (measurableSet_le measurable_const
      (projected_test (H i) (hv i)).1) measurable_const measurable_const,fun σ => ?_⟩
    unfold T
    split <;> norm_num
  have hu (i) : DependsOn (T i) (H i) := by
    intro σ τ he
    simp only [T,P,predictOld_on (H i) (W i) he]
  refine (hs.bounded hS hm hb hd hw zero_lt_one
    (.of_forall fun i => ⟨ht i,hu i⟩)).congr fun i => ?_
  simp_rw [mul_comm (T i _)]
  rw [projected_integral ((hv i).integrable vacuum) (ht i).1 (hu i)
    (((hv i).mul (ht i)).integrable vacuum)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change P i σ * T i σ = |P i σ|
  by_cases ha : 0 ≤ P i σ
  · simp [T,ha,abs_of_nonneg ha]
  simp [T,ha,abs_of_neg (lt_of_not_ge ha)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
