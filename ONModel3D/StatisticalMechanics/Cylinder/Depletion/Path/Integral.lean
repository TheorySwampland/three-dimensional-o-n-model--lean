module

public import ONModel3D.StatisticalMechanics.Cylinder.Depletion.Path.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Path
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Integrate a continuous reading along a prescribed list of visits.
On the unit cube each visit stays below the starting amplitudes. A
continuous majorant can therefore be integrated along the very same
list when passing to limits of readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion.Path

open Filter MeasureTheory Function FixedCenter.Large
open scoped Topology

variable {I : Type} [DecidableEq I] {f g : (I → ℝ) → ℝ}

theorem S_const_mul (l : List I) (a : ℝ) (f : (I → ℝ) → ℝ) :
    S l (fun x => a * f x) = fun x => a * S l f x := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [S, ih, Wick.sweep_const_mul, S]

theorem S_sum {J : Type*} (l : List I) (s : Finset J) {v : J → (I → ℝ) → ℝ}
    (hv : ∀ j, Continuous (v j)) :
    S l (fun x => ∑ j ∈ s, v j x) = fun x => ∑ j ∈ s, S l (v j) x := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [S, ih, Wick.sweep_sum i s (fun j => continuous_S l (hv j))]
    rfl

theorem S_mono (l : List I) (hf : Continuous f) (hg : Continuous g)
    (hle : ∀ x ∈ Set.Icc 0 1, f x ≤ g x) {x : I → ℝ} (hx : x ∈ Set.Icc 0 1) :
    S l f x ≤ S l g x := by
  induction l generalizing x with
  | nil => exact hle x hx
  | cons i l ih =>
    exact Sign.sweep_mono (continuous_S l hf) (continuous_S l hg) hx.1
      (fun _ hy h => ih ⟨hy,h.trans hx.2⟩) i

theorem S_bound (l : List I) (hf : Continuous f) (hg : Continuous g)
    (hle : ∀ x ∈ Set.Icc 0 1, |f x| ≤ g x) {x : I → ℝ} (hx : x ∈ Set.Icc 0 1) :
    ‖S l f x‖ ≤ S l g x := by
  rw [Real.norm_eq_abs, abs_le]
  have h := S_mono (f := fun x => (-1:ℝ) * f x) l (continuous_const.mul hf) hg
    (fun y hy => by rw [neg_one_mul]; exact (neg_le_abs _).trans (hle y hy)) hx
  rw [congrFun (S_const_mul l (-1) f) x, neg_one_mul] at h
  exact ⟨neg_le.mp h,S_mono l hf hg (fun y hy => (le_abs_self _).trans (hle y hy)) hx⟩

variable {v : ℕ → (I → ℝ) → ℝ}

theorem tendsto_S (l : List I) (hv : ∀ n, Continuous (v n)) (hg : Continuous g)
    (hb : ∀ n x, x ∈ Set.Icc 0 1 → |v n x| ≤ g x)
    (ht : ∀ x ∈ Set.Icc 0 1, Tendsto (fun n => v n x) atTop (𝓝 (f x)))
    {x : I → ℝ} (hx : x ∈ Set.Icc 0 1) :
    Tendsto (fun n => S l (v n) x) atTop (𝓝 (S l f x)) := by
  induction l generalizing x with
  | nil => exact ht x hx
  | cons i l ih =>
    have hi {t : ℝ} (ht : t ∈ Set.uIoc 0 (x i)) : update x i t ∈ Set.Icc 0 1 := by
      rw [Set.uIoc_of_le (show 0 ≤ x i from hx.1 i)] at ht
      refine ⟨fun j => ?_,fun j => ?_⟩
      · by_cases h : j = i
        · subst j; simpa using ht.1.le
        simpa [h] using hx.1 j
      · by_cases h : j = i
        · subst j; simpa using ht.2.trans (hx.2 i)
        simpa [h] using hx.2 j
    simp only [S, Wick.sweep]
    refine tendsto_const_nhds.mul ?_
    exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun t => S l g (update x i t))
      (.of_forall fun n => ((continuous_S l (hv n)).comp
        (Wick.continuous_line i x)).aestronglyMeasurable)
      (.of_forall fun n => .of_forall fun _ h => S_bound l (hv n) hg (hb n) (hi h))
      (((continuous_S l hg).comp (Wick.continuous_line i x)).intervalIntegrable _ _)
      (.of_forall fun _ h => ih (hi h))

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  [CompactSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {w : Ω → ℝ} {ξ : Ω → I → ℝ}

theorem tendsto_integral_S (l : List I) (hw : Continuous w) (hξ : Continuous ξ)
    (hx : ∀ σ, ξ σ ∈ Set.Icc 0 1) (hv : ∀ n, Continuous (v n)) (hg : Continuous g)
    (hb : ∀ n x, x ∈ Set.Icc 0 1 → |v n x| ≤ g x)
    (ht : ∀ x ∈ Set.Icc 0 1, Tendsto (fun n => v n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => ∫ σ, w σ * S l (v n) (ξ σ) ∂μ) atTop
      (𝓝 (∫ σ, w σ * S l f (ξ σ) ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun σ => ‖w σ‖ * S l g (ξ σ))
    (fun n => (hw.mul ((continuous_S l (hv n)).comp hξ)).aestronglyMeasurable)
    ((hw.norm.mul ((continuous_S l hg).comp hξ)).integrable_of_hasCompactSupport
      (.of_compactSpace _)) (fun n => .of_forall fun σ => ?_)
    (.of_forall fun σ => tendsto_const_nhds.mul (tendsto_S l hv hg hb ht (hx σ)))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (S_bound l (hv n) hg (hb n) (hx σ)) (norm_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion.Path
end
