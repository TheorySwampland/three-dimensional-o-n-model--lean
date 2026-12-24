module

public import ONModel3D.StatisticalMechanics.Stiffness.Color.Path
public import ONModel3D.StatisticalMechanics.Stiffness.Mark.Average
public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Bound

/-! The covariance bound in arbitrary real fields in terms of the mean marked
kernel of any unit axis. The two kernels of open paths are read with different
continuations to negative radii, which the paths never visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple

open Function MeasureTheory
open LeeYang (prior mean)
open FixedCenter.Large.Wick (path walk sweep)
open FixedCenter.Large.Response (scale)
open scoped InnerProductSpace

section Path

variable {V : Type*} [Fintype V] [DecidableEq V] {J : V → V → ℝ} {g g' : V → (V → ℝ) → ℝ}

/-- Open paths only read nonnegative radii. -/
theorem path_congr (h : ∀ i r, (∀ x, 0 ≤ r x) → g i r = g' i r) (i : V) {r : V → ℝ}
    (hr : ∀ x, 0 ≤ r x) : path J g i r = path J g' i r := by
  have hs (i : V) {f f' : (V → ℝ) → ℝ} (hf : ∀ r, (∀ x, 0 ≤ r x) → f r = f' r) (r : V → ℝ)
      (hr : ∀ x, 0 ≤ r x) : sweep i f r = sweep i f' r := by
    refine congrArg (r i * ·) (intervalIntegral.integral_congr fun t ht => ?_)
    rw [Set.uIcc_of_le (hr i)] at ht
    exact hf _ (Color.update_nonneg' hr ht.1)
  have hw (n : ℕ) : ∀ i r, (∀ x, 0 ≤ r x) → walk J g n i r = walk J g' n i r := by
    induction n with
    | zero => exact fun i r hr => hs i (h i) r hr
    | succ n ih =>
      intro i r hr
      refine hs i (f := fun r => ∑ x, J i x * walk J g n x r)
        (f' := fun r => ∑ x, J i x * walk J g' n x r) (fun r hr => ?_) r hr
      exact Finset.sum_congr rfl fun x _ => by rw [ih x r hr]
  exact tsum_congr fun n => hw n i r hr

end Path

variable {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ+} {J : V → V → ℝ} {H : V → SpinSpace N}
  {p u w : SpinSpace N}

theorem openKernel_eq (J : V → V → ℝ) (H : V → SpinSpace N) (i j : V) :
    Predict.openKernel J H i j = Mark.openKernel J H i j := by
  have h1 : Predict.vacuum J H 1 = LeeYang.partition (Mark.spinAction J H) := Predict.vacuum_one
  rw [Predict.openKernel, Mark.openKernel, h1]
  refine congrArg (· / _) (path_congr (fun k r hr => ?_) i fun _ => zero_le_one)
  have h2 (σ : V → Spin N) : Predict.joined (r, σ) = scale r σ :=
    funext fun x => by rw [Predict.joined, abs_of_nonneg (hr x), scale]
  have h3 : Predict.radius N r = Mark.tone N r :=
    Finset.prod_congr rfl fun x _ => by rw [Predict.radial, abs_of_nonneg (hr x)]
  by_cases hk : k = j
  · simp only [Mark.pin, hk, ite_true, Predict.vacuum, Predict.shell, Predict.total, h2, h3,
      one_mul, Mark.shellMean]
    rfl
  · simp only [Mark.pin, hk, ite_false, Mark.shellMean, integral_zero, mul_zero]

/-- The covariance of two components in arbitrary real fields is at most the mean
of the marked kernel of any unit axis, continuity/real-wick.md (1). -/
theorem covariance_le_mean (hN : 2 ≤ N.val) (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y)
    (hp : ‖p‖ = 1) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (i j : V) :
    mean (Mark.spinAction J H) (fun σ => ⟪u, (σ i).val⟫_ℝ * ⟪w, (σ j).val⟫_ℝ) -
        mean (Mark.spinAction J H) (fun σ => ⟪u, (σ i).val⟫_ℝ) *
          mean (Mark.spinAction J H) (fun σ => ⟪w, (σ j).val⟫_ℝ) ≤
      mean (Mark.spinAction J H) (Mark.axisKernel J H p i j) := by
  have h := (le_abs_self _).trans (Predict.covariance_le (h := H) hJ hJ0 i j u w)
  rw [hu, hw, one_mul, one_mul, openKernel_eq, ← Mark.mean_axisKernel_open hN hp] at h
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple
end
