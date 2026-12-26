module

public import ONModel3D.StatisticalMechanics.Cylinder.Cyclic.Heat
public import Mathlib.MeasureTheory.Function.SimpleFuncDense
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! A common sequence of finite atomic spin grids approximates every continuous cylinder observable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cyclic

open Finset MeasureTheory Filter
open scoped Topology Matrix

def sequence (N : ℕ+) : ℕ → Spin N :=
  have : Nonempty (Spin N) := (sphereLaw N).nonempty_of_neZero
  TopologicalSpace.denseSeq (Spin N)

theorem sequence_dense (N : ℕ+) : DenseRange (sequence N) :=
  have : Nonempty (Spin N) := (sphereLaw N).nonempty_of_neZero
  TopologicalSpace.denseRange_denseSeq (Spin N)

def point (N : ℕ+) (n : ℕ) (j : Fin (n+1)) : Spin N := sequence N j.val

def nearest (N : ℕ+) (n : ℕ) (s : Spin N) : Fin (n+1) :=
  Fin.ofNat (n+1) (SimpleFunc.nearestPtInd (sequence N) n s)

theorem measurable_nearest (N : ℕ+) (n : ℕ) : Measurable (nearest N n) :=
  (measurable_of_countable (Fin.ofNat (n+1))).comp
    (SimpleFunc.nearestPtInd (sequence N) n).measurable

theorem point_limit {N : ℕ+} (s : Spin N) :
    Tendsto (fun n => point N n (nearest N n s)) atTop (𝓝 s) := by
  refine (SimpleFunc.tendsto_nearestPt (sequence_dense N s)).congr (fun n => ?_)
  have h : (nearest N n s).val = SimpleFunc.nearestPtInd (sequence N) n s :=
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le (SimpleFunc.nearestPtInd_le _ _ _))
  rw [point, h]
  rfl

def weight (N : ℕ+) (n : ℕ) (j : Fin (n+1)) : ℝ :=
  √(((sphereLaw N).map (nearest N n)).real {j})

theorem weight_sq (N : ℕ+) (n : ℕ) (j : Fin (n+1)) :
    weight N n j ^ 2 = ((sphereLaw N).map (nearest N n)).real {j} :=
  Real.sq_sqrt measureReal_nonneg

variable {R : Type} [Fintype R] [DecidableEq R]

theorem grid_integral (N : ℕ+) (n : ℕ) (f : (R → Spin N) → ℝ) :
    (∑ σ : R → Fin (n+1), (∏ i, weight N n (σ i) ^ 2) * f (point N n ∘ σ)) =
      ∫ σ, f (fun i => point N n (nearest N n (σ i))) ∂Measure.pi (fun _ : R => sphereLaw N) := by
  have hm := measurable_nearest N n
  have : IsProbabilityMeasure ((sphereLaw N).map (nearest N n)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have he : (Measure.pi (fun _ : R => sphereLaw N)).map (fun σ i => nearest N n (σ i)) =
      Measure.pi (fun _ : R => (sphereLaw N).map (nearest N n)) :=
    Measure.pi_map_pi fun _ => hm.aemeasurable
  have h := integral_map (μ := Measure.pi (fun _ : R => sphereLaw N))
    (φ := fun σ i => nearest N n (σ i))
    (Measurable.of_eval fun i => hm.comp (measurable_pi_apply i)).aemeasurable
    (f := fun σ => f (point N n ∘ σ)) (measurable_of_finite _).aestronglyMeasurable
  rw [he, integral_fintype Integrable.of_finite] at h
  refine Eq.trans (sum_congr rfl fun σ _ => ?_) h
  simp only [weight_sq, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod, smul_eq_mul]

theorem grid_limit (N : ℕ+) (f : (R → Spin N) → ℝ) (hf : Continuous f) :
    Tendsto (fun n => ∑ σ : R → Fin (n+1), (∏ i, weight N n (σ i) ^ 2) * f (point N n ∘ σ))
      atTop (𝓝 (∫ σ, f σ ∂Measure.pi (fun _ : R => sphereLaw N))) := by
  simp_rw [grid_integral]
  obtain ⟨c, hc⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  refine tendsto_integral_of_dominated_convergence (fun _ => c) (fun n => ?_)
    (integrable_const c) (fun _ => Eventually.of_forall fun _ => hc _ (Set.mem_univ _))
      (Eventually.of_forall fun σ => ?_)
  · exact ((measurable_of_finite (fun τ : R → Fin (n+1) => f (point N n ∘ τ))).comp
      (Measurable.of_eval fun i => (measurable_nearest N n).comp
        (measurable_pi_apply i))).aestronglyMeasurable
  · exact (hf.tendsto σ).comp (tendsto_pi_nhds.mpr fun i => point_limit (σ i))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cyclic
end
