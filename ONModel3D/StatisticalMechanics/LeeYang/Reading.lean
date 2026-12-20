module

public import ONModel3D.StatisticalMechanics.LeeYang.Signal
public import ONModel3D.StatisticalMechanics.LeeYang.Mixed
import Mathlib.Tactic.Ring

/-! Uniform control of all coordinate derivatives under linear combinations
and directional differentiation, continuity/cone-source.md, lines 105–113. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Filter
open scoped Topology

open MvPolynomial MeasureTheory

variable {I : Type*} {N : ℕ+} {a : Fin N} {x v b : Axis I N → ℝ}

variable [Fintype I] {P Q : ℕ → MvPolynomial (Axis I N) ℝ}
    {W V : (I → Spin N) → ℂ} {M B : ℝ}

theorem mass_nonneg (v : Axis I N → ℝ) : 0 ≤ mass v :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem Reads.tendsto (h : Reads a x P W M) :
    Tendsto (fun m => (eval x (P m) : ℂ)) atTop (𝓝 (∫ σ, W σ ∂prior I N)) := by
  simpa only [mixed,marks,one_mul] using (h.2.2 []).2

theorem Reads.sub (h : Reads a x P W M) (g : Reads a x Q V B) :
    Reads a x (fun m => P m-Q m) (fun σ => W σ-V σ) (M+B) := by
  refine ⟨h.1.sub g.1,add_nonneg h.2.1 g.2.1,fun l => ?_⟩
  have hi : Integrable (fun σ => marks a l σ * W σ) (prior I N) := ((continuous_marks a l).mul h.1).integrable_of_hasCompactSupport
    (μ := prior I N) (.of_compactSpace _)
  have hj : Integrable (fun σ => marks a l σ * V σ) (prior I N) := ((continuous_marks a l).mul g.1).integrable_of_hasCompactSupport
    (μ := prior I N) (.of_compactSpace _)
  simp only [mixed_sub,map_sub,Complex.ofReal_sub,mul_sub,integral_sub hi hj]
  exact ⟨fun m => (norm_sub_le _ _).trans (add_le_add ((h.2.2 l).1 m) ((g.2.2 l).1 m)),
    (h.2.2 l).2.sub (g.2.2 l).2⟩

theorem Reads.sum {E : Type*} {R : E → ℕ → MvPolynomial (Axis I N) ℝ}
    {U : E → (I → Spin N) → ℂ} {D : E → ℝ} (S : Finset E)
    (h : ∀ i ∈ S, Reads a x (R i) (U i) (D i)) :
    Reads a x (fun m => ∑ i ∈ S, R i m) (fun σ => ∑ i ∈ S, U i σ) (∑ i ∈ S, D i) := by
  refine ⟨continuous_finsetSum S (fun i hi => (h i hi).1),
    Finset.sum_nonneg (fun i hi => (h i hi).2.1),fun l => ?_⟩
  simp only [mixed_sum,map_sum,Complex.ofReal_sum,Finset.mul_sum]
  refine ⟨fun m => (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi =>
    ((h i hi).2.2 l).1 m),?_⟩
  rw [integral_finsetSum S (f := fun i σ => marks a l σ * U i σ) (fun i hi =>
    ((continuous_marks a l).mul (h i hi).1).integrable_of_hasCompactSupport (.of_compactSpace _))]
  exact tendsto_finsetSum S fun i hi => ((h i hi).2.2 l).2

theorem Reads.lift (h : Reads a x P W M) (hx : x none = 1) :
    Reads a x (fun m => -(X none ^ 2) * P m) (fun σ => -W σ) M := by
  refine ⟨h.1.neg,h.2.1,fun l => ?_⟩
  simp only [mixed_step,map_mul,map_neg,map_pow,eval_X,hx,one_pow,neg_one_mul,
    Complex.ofReal_neg,norm_neg,mul_neg,integral_neg]
  exact ⟨(h.2.2 l).1,(h.2.2 l).2.neg⟩

theorem integral_signal_mul (a : Fin N) (v : Axis I N → ℝ) (l : List (I × Fin N))
    (hw : Continuous W) :
    (∫ σ, marks a l σ * (signal a v σ * W σ) ∂prior I N) =
      ∑ p : I × Fin N, (v (some p) : ℂ) * ∫ σ, marks a (p::l) σ * W σ ∂prior I N := by
  have he (σ : I → Spin N) : marks a l σ * (signal a v σ * W σ) =
      ∑ p : I × Fin N, (v (some p) : ℂ) * (marks a (p::l) σ * W σ) := by
    rw [signal_eq_sum,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [marks]; ring
  simp_rw [he]
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  · intro p _
    exact (((continuous_marks a (p::l)).mul hw).const_mul _).integrable_of_hasCompactSupport
      (.of_compactSpace _)

theorem Reads.differentiate (h : Reads a x P W M) (hv : v none = 0) :
    Reads a x (fun m => dir v (P m)) (fun σ => signal a v σ * W σ) (mass v * M) := by
  refine ⟨(continuous_signal a v).mul h.1,mul_nonneg (mass_nonneg _) h.2.1,fun l => ?_⟩
  simp only [mixed_dir l hv,map_sum,map_mul,eval_C,Complex.ofReal_sum,Complex.ofReal_mul]
  constructor
  · intro m
    rw [mass,Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((h.2.2 (p::l)).1 m) (abs_nonneg _)
  · rw [integral_signal_mul _ _ _ h.1]
    exact tendsto_finsetSum _ fun p _ => ((h.2.2 (p::l)).2.const_mul _)

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
