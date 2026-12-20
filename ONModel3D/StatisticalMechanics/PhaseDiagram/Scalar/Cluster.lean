module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.BinaryMask
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.OddBound

/-! The finite measure on open edges and its exterior cluster in
continuity/scalar-variance/finite.md, equations (4)–(7). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Binary

open MeasureTheory
open scoped Classical

variable {β : ℝ} {l : ℕ}

def component (o : Bits l) : Set Site :=
  Reveal.cluster (graph (edges o)) (box l : Set Site)ᶜ

def clusters (β : ℝ) (l : ℕ) (x y : Site) : Measure (Bits l) :=
  Measure.sum fun o => ENNReal.ofReal (H β l (atom l x + atom l y) o / (k l β)^2) •
    Measure.dirac o

instance (β : ℝ) (l : ℕ) (x y : Site) : IsFiniteMeasure (clusters β l x y) := by
  constructor
  rw [clusters, Measure.sum_apply_of_countable, tsum_fintype]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top

theorem H_nonneg (hb : 0 ≤ β) (p : Index l) (o : Bits l) : 0 ≤ H β l p o := by
  have ht : 0 ≤ Real.tanh β := by
    rw [Real.tanh_eq]
    exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (by positivity)
  have hu : (Real.tanh β)^2 ∈ Set.Icc (0:ℝ) 1 := ⟨sq_nonneg _, (Real.tanh_sq_lt_one _).le⟩
  unfold H
  exact Finset.sum_nonneg fun D _ => Finset.sum_nonneg fun F _ => Finset.sum_nonneg fun ω _ =>
    ite_nonneg (mul_nonneg (mul_nonneg (mass_nonneg ht D) (mass_nonneg ht F))
      (Reveal.weight_nonneg hu ω)) le_rfl

theorem clusters_real (hb : 0 ≤ β) (l : ℕ) (x y : Site) (A : Set (Bits l)) :
    (clusters β l x y).real A =
      ∑ o : Bits l with o ∈ A, H β l (atom l x + atom l y) o / (k l β)^2 := by
  rw [Measure.real, clusters, Measure.sum_apply_of_countable, tsum_fintype,
    Finset.sum_filter]
  simp only [smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_ne_top _ _))]
  refine Finset.sum_congr rfl fun o _ => ?_
  by_cases ho : o ∈ A
  · simp [ho,
      ENNReal.toReal_ofReal (div_nonneg (H_nonneg hb _ _) (sq_nonneg _))]
  · simp [Measure.dirac_apply, Set.indicator, ho]

theorem edges_mask (D F ω : Bits l) : edges (mask D F ω) = edges D ∪ edges F ∪ edges ω := by
  ext e
  by_cases h : e ∈ bonds l <;> simp [edges, h, mask]

theorem component_mask (D F ω : Bits l) : component (mask D F ω) = ghost D F ω := by
  rw [component, edges_mask]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Binary
end
