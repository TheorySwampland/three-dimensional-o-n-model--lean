module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.WallMoment

/-! A signed interior observable needs only first-moment control of
its large wall predictions. The cutoff is fixed before the mesh
limit and may depend on the requested accuracy. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical BoundedContinuousFunction
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ}
  {h : Realizes ν S p u Q} {D H : ι → Set Site} {W X : ι → Reading}
open Stress.Fixed.Gap.Report renaming Test → TestBound
theorem predicted_int {X : Reading} (hi : Integrable X vacuum) (H : Set Site) :
    Integrable (predictOld H X) vacuum := by
  have he : vacuum[X | StatisticalMechanics.CenterPlane.observed 2 H] =ᵐ[vacuum] predictOld H X :=
    ProbabilityTheory.condExp_ae_eq_integral_condExpKernel
      (StatisticalMechanics.CenterPlane.observed_le _ _) hi
  exact integrable_condExp.congr he

theorem paired_tail {P T : Reading} (hp : Integrable P vacuum) (ht : TestBound T 1)
    (M : ℝ) :
    |∫ σ, P σ * T σ ∂vacuum| ≤ (∫ σ, (|P σ| - M)⁺ ∂vacuum) +
      M * ∫ σ, |T σ| ∂vacuum := by
  have hi : Integrable (fun σ => (|P σ| - M)⁺) vacuum :=
    (hp.abs.sub (integrable_const M)).sup (integrable_const (0:ℝ))
  have hj := (ht.integrable vacuum).abs.const_mul M
  rw [← integral_const_mul,← integral_add hi hj]
  have hu := hp.mul_bdd ht.1.aestronglyMeasurable (c := 1)
    (.of_forall fun σ => (Real.norm_eq_abs _).trans_le (ht.2 σ))
  refine abs_integral_le_integral_abs.trans (integral_mono hu.abs (hi.add hj) fun σ => ?_)
  change |P σ * T σ| ≤ (|P σ| - M)⁺ + M * |T σ|
  rw [abs_mul,← sub_le_iff_le_add,← sub_mul]
  exact (mul_le_mul_of_nonneg_right (le_posPart _) (abs_nonneg _)).trans
    (mul_le_of_le_one_right (posPart_nonneg _) (ht.2 _))

theorem Resets.by_tail {R : ι → Set Site} (ht : Tendsto
    (fun i => ∫ σ, |predictOld (H i) (W i) σ| ∂vacuum) l (𝓝 0))
    (hw : ∀ i, TestBound (W i) 1) (hd : ∀ᶠ i in l, DependsOn (W i) (D i))
    (hr : ∀ᶠ i in l, Resets (R i) (H i) ∧ D i ∩ R i ⊆ H i)
    (hx : ∀ᶠ i in l, Measurable (X i) ∧ Integrable (X i) vacuum ∧ DependsOn (X i) (R i))
    (hu : ∀ ε > (0:ℝ), ∃ M ≥ (0:ℝ), ∀ᶠ i in l,
      (∫ σ, (|predictOld (H i) (X i) σ| - M)⁺ ∂vacuum) < ε) :
    Tendsto (fun i => ∫ σ, X i σ * W i σ ∂vacuum) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨M,hm,he⟩ := hu _ (half_pos hε)
  have hs := ht.const_mul M
  rw [mul_zero] at hs
  filter_upwards [hd,hr,hx,he,hs.eventually_lt_const (half_pos hε)] with i hi ho hv hh hh'
  rw [Real.dist_eq,sub_zero,ho.1.projected_pair ho.2 hv.1 hv.2.1 hv.2.2 (hw i) hi]
  exact (paired_tail (predicted_int hv.2.1 _) (projected_test _ (hw i)) M).trans_lt
    ((add_lt_add hh hh').trans_eq (add_halves ε))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
