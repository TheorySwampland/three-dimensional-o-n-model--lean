module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Matrix

/-! Split the physical flux integral into three integrals with
parameter-independent matrix coefficients. Each summand is absolutely
integrable by its own geometric estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic

open MeasureTheory
open Delete.Exterior.Packing (History Admits Active sites rate addOne)
open Delete.Exterior.Packing renaming Geometry → PackingGeometry, density → cost
open scoped Classical Topology

variable {E J : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [Fintype J]
    {ν : Measure E} {c B A δ R r t : ℝ} {M : ℕ} {s : Slots E J}
    {G : Slots E J → ℝ → ℝ} {V : E → Matrix3} {L : TensorRead E J}

omit [NormedAddCommGroup E] [MeasurableSpace E] in
theorem split_form (V : E → Matrix3) (L : TensorRead E J) (s : Slots E J)
    (G : Slots E J → ℝ → ℝ) (t : ℝ) (y : E) :
    addOne G s t (transport V L s t) y =
      ∑ d : Fin 3, t^d.val * addOne G s t (matrixCoefficients V L s d) y := by
  simp only [addOne,transport_eq,smul_eq_mul,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem split_flux (hg : PackingGeometry ν c B M) (hs : History c s)
    (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (ha : ∀ d, Active ν c δ s (matrixCoefficients V L s d))
    (hb : ∀ y, Admits c (sites s) y → ∀ j, ‖G ((y,j)::s) t‖ ≤ cost A ((y,j)::s) * R)
    (hm : ∀ d, AEStronglyMeasurable (addOne G s t (matrixCoefficients V L s d)) ν) :
    (∫ y, addOne G s t (transport V L s t) y ∂ν) =
      flux ν (matrixCoefficients V L) G s t := by
  have hi (d) := ((hg.budget hs).integral hg.positive hg.unit hg.bound
    (show 0 ≤ δ * A^((sites s).card+1) * R by positivity) (hg.overlap _)
    (hm d) ((ha d).dominated hg.positive hA hR hb)).1
  simp_rw [split_form]
  rw [integral_finsetSum _ fun d _ => (hi d).const_mul _]
  simp only [flux,integral_const_mul]

theorem Ward.of_matrix (hg : PackingGeometry ν c B M)
    (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (ha : ∀ s, History c s → ∀ u : ℝ, |u| ≤ 1 → Active ν c δ s (transport V L s u))
    (hb : ∀ s, History c s → ∀ t ∈ Metric.ball (0:ℝ) r, ‖G s t‖ ≤ cost A s * R)
    (hm : ∀ s, History c s → ∀ d, ∀ t ∈ Metric.ball (0:ℝ) r,
      AEStronglyMeasurable (addOne G s t (matrixCoefficients V L s d)) ν)
    (hd : ∀ s, History c s → ∀ t ∈ Metric.ball (0:ℝ) r,
      HasDerivAt (G s) (∫ y, addOne G s t (transport V L s t) y ∂ν) t) :
    Ward ν c A (3*δ) R r (matrixCoefficients V L) G := by
  have he (s) (hs : History c s) := matrix_active (ha s hs 0 (by norm_num))
    (ha s hs 1 (by norm_num)) (ha s hs (-1) (by norm_num))
  refine ⟨he,hb,hm,?_⟩
  intro s hs t ht
  exact (hd s hs t ht).congr_deriv (split_flux hg hs hA (by positivity) hR (he s hs)
    (fun y hy j => hb ((y,j)::s) ⟨hs,hy⟩ t ht) (fun d => hm s hs d t ht))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic
