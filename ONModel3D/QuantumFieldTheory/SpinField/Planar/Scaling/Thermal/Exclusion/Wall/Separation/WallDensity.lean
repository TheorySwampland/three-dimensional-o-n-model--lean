module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.WallExpansion

/-! A uniform second moment on the upper side permits taking the
closure of the vanishing tests in the prediction norm on the lower
side. The angular factor on the upper side can vary with the mesh. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory
open scoped Topology
open Stress.Fixed.Gap.Report renaming Test → TestBound

variable {ι : Type*} {l : Filter ι} {A D H : ι → Set Site} {X Y : ι → Reading}

theorem Resets.dense (hr : ∀ᶠ i in l, Resets (A i) (H i) ∧ D i ∩ A i ⊆ H i)
    (hx : ∀ᶠ i in l, (∃ C, TestBound (X i) C) ∧ DependsOn (X i) (A i))
    (hy : ∀ᶠ i in l, (∃ C, TestBound (Y i) C) ∧ DependsOn (Y i) (D i))
    {B : ℝ} (hb : ∀ᶠ i in l, (∫ σ, predictOld (H i) (X i) σ ^ 2 ∂vacuum) ≤ B)
    (hz : ∀ ε > (0:ℝ), ∃ (r : ℕ) (Z : Fin r → ι → Reading),
      (∀ᶠ i in l, (∫ σ, (predictOld (H i) (Y i) σ -
        ∑ k, predictOld (H i) (Z k i) σ)^2 ∂vacuum) < ε) ∧
      ∀ k, (∀ᶠ i in l, (∃ C, TestBound (Z k i) C) ∧ DependsOn (Z k i) (D i)) ∧
        Tendsto (fun i => ∫ σ, X i σ * Z k i σ ∂vacuum) l (𝓝 0)) :
    Tendsto (fun i => ∫ σ, X i σ * Y i σ ∂vacuum) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let d := ε/2 / (Real.sqrt B + 1)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨r,Z,he,hz'⟩ := hz _ (pow_pos hd 2)
  have ht := tendsto_finsetSum Finset.univ fun k _ => (hz' k).2
  rw [Finset.sum_const_zero] at ht
  filter_upwards [hr,hx,hy,hb,he,eventually_all.mpr (fun k => (hz' k).1),
    Metric.tendsto_nhds.mp ht _ (half_pos hε)] with i hi hu hv hw he' hz'' ht'
  obtain ⟨⟨_,hx'⟩,ha⟩ := hu
  obtain ⟨⟨_,hy'⟩,hb'⟩ := hv
  rw [Real.dist_eq] at ht' ⊢
  refine (abs_sub_le _ (∑ k, ∫ σ, X i σ * Z k i σ ∂vacuum) _).trans_lt
    ((add_lt_add ?_ ht').trans_eq (add_halves ε))
  rw [hi.1.predict_product hi.2 hx' ha hy' hb']
  have heq (k) :
      (∫ σ, X i σ * Z k i σ ∂vacuum) =
        ∫ σ, predictOld (H i) (X i) σ * predictOld (H i) (Z k i) σ ∂vacuum := by
    obtain ⟨⟨_,hu'⟩,hd'⟩ := hz'' k
    exact hi.1.predict_product hi.2 hx' ha hu' hd'
  simp_rw [heq]
  have hp (k) : ∃ C, TestBound (predictOld (H i) (Z k i)) C := by
    obtain ⟨C,hC⟩ := (hz'' k).1
    exact ⟨C,projected_test _ hC⟩
  refine (prediction_gap (projected_test (H i) hx') ⟨_,projected_test _ hy'⟩ hp).trans_lt ?_
  have ht := (Real.sqrt_le_sqrt he'.le).trans_eq (Real.sqrt_sq hd.le)
  refine (mul_le_mul (Real.sqrt_le_sqrt hw) ht (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_lt ?_
  have hc : (Real.sqrt B + 1)*d = ε/2 := mul_div_cancel₀ _ (by positivity)
  exact (mul_lt_mul_of_pos_right (lt_add_one _) hd).trans_eq hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
