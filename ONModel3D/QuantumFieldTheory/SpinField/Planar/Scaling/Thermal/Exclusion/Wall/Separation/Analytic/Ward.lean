module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Taylor
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-! A separated first Ward equation with a quadratic transport kernel
is sufficient for real analyticity of the scalar pairing. The labels
already present can stay fixed while the number of stress insertions
in the estimate is arbitrary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic

open MeasureTheory
open Delete.Exterior.Packing (History Active sites addOne price)
open Delete.Exterior.Packing renaming Geometry → PackingGeometry, density → cost
open scoped Classical Topology

variable {E J : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [Fintype J]
    {ν : Measure E} {c B A δ R r t : ℝ} {M : ℕ}
    {K : Coefficients E J} {G : Slots E J → ℝ → ℝ} {s : Slots E J}

def weighted (G : Slots E J → ℝ → ℝ) : Readout E J :=
  fun s k u => u^k * G s u

def flux (ν : Measure E) (K : Coefficients E J) (G : Slots E J → ℝ → ℝ)
    (s : Slots E J) (t : ℝ) :=
  ∑ d : Fin 3, t^d.val * ∫ y, addOne G s t (K s d) y ∂ν

structure Ward (ν : Measure E) (c A δ R r : ℝ)
    (K : Coefficients E J) (G : Slots E J → ℝ → ℝ) : Prop where
  active : ∀ s, History c s → ∀ d, Active ν c δ s (K s d)
  rough : ∀ s, History c s → ∀ t ∈ Metric.ball (0:ℝ) r, ‖G s t‖ ≤ cost A s * R
  measured : ∀ s, History c s → ∀ d, ∀ t ∈ Metric.ball (0:ℝ) r,
    AEStronglyMeasurable (addOne G s t (K s d)) ν
  first : ∀ s, History c s → ∀ t ∈ Metric.ball (0:ℝ) r,
    HasDerivAt (G s) (flux ν K G s t) t

omit [NormedAddCommGroup E] [MeasurableSpace E] in
theorem weighted_insert (K : Coefficients E J) (G : Slots E J → ℝ → ℝ)
    (s : Slots E J) (k : ℕ) (d : Fin 3) (t : ℝ) :
    insertion K (weighted G) s k d t = fun y => t^(k+d.val) * addOne G s t (K s d) y := by
  funext y
  rw [insertion,addOne,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem Ward.layer (h : Ward ν c A δ R r K G) : Layer ν c r K (weighted G) := by
  constructor
  · intro s hs k d t ht
    rw [weighted_insert]
    exact (h.measured s hs d t ht).const_mul _
  intro s hs k t ht
  refine ((hasDerivAt_pow k t).mul (h.first s hs t ht)).congr_deriv ?_
  simp only [speed,weighted_insert,weighted,integral_const_mul,flux,Finset.mul_sum,pow_add,mul_assoc]

theorem Ward.initial (h : Ward ν c A δ R r K G) (hr : r ≤ 1) (q : ℝ) :
    Growth c A R q r 0 (weighted G) := by
  intro p s hs _ k _ t ht
  rw [weighted,norm_mul]
  have he : ‖t‖ ≤ 1 := by simpa only [dist_zero_right] using ((Metric.mem_ball.mp ht).trans_le hr).le
  simp only [bound,pow_zero,mul_one,Nat.ascFactorial_zero,Nat.cast_one,norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) he)).trans
    (h.rough s hs t ht)

variable [BorelSpace E] [SecondCountableTopology E]

theorem Ward.iterate (h : Ward ν c A δ R r K G) (hg : PackingGeometry ν c B M)
    (hr : r ≤ 1) (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hR : 0 ≤ R) (n : ℕ) :
    let F : Readout E J := fun s k => iteratedDeriv n (weighted G s k)
    Layer ν c r K F ∧ Growth c A R (ratio c B A δ M) r n F := by
  induction n with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact ⟨h.layer,h.initial hr _⟩
  | succ n ih =>
    simp only [iteratedDeriv_succ]
    exact ⟨ih.1.derivative hg hA hδ hR h.active ih.2,ih.2.step hg hA hδ hR h.active ih.1⟩

theorem Ward.analytic (h : Ward ν c A δ R r K G) (hg : PackingGeometry ν c B M)
    (hr : 0 < r) (hu : r ≤ 1) (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hR : 0 ≤ R) :
    AnalyticAt ℝ (G []) 0 := by
  have he : weighted G [] 0 = G [] := by funext t; simp [weighted]
  rw [← he]
  refine analytic_of_factorial (ratio_pos hg hA hδ) hR hr ?_ ?_
  · intro n t ht
    exact ((h.iterate hg hu hA hδ hR n).1.step [] (by trivial) 0 t ht).differentiableAt
  intro n t ht
  have hv := (h.iterate hg hu hA hδ hR n).2 0 [] (by trivial) le_rfl 0 le_rfl t ht
  simpa only [cost,sites,List.map_nil,List.toFinset_nil,price,Finset.prod_empty,
    Finset.card_empty,pow_zero,one_mul,bound,zero_add,Nat.one_ascFactorial] using hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic
end
