module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Actual

/-! Integrate the complete sequence of corrected rows before testing
an arbitrary signed cylinder. The privately tilted marginal is kept
throughout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision

open Finset Growth
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extent combine group)
open scoped Classical

variable {B : Type} [Fintype B] {m i k N : ℕ} {e : Experiment B m}

def fold (e : Experiment B m) (i k : ℕ) (g : Word B N → ℝ)
    (x : Word B (combine N (extent m k))) :=
  (update e.rules i k (group B N (extent m k) x)).mean g

theorem fold_abs (e : Experiment B m) (i k : ℕ) {g : Word B N → ℝ} (hg : ∀ x, |g x| ≤ 1)
    (x : Word B (combine N (extent m k))) : |fold e i k g x| ≤ 1 :=
  Law.abs_mean_bound _ hg

private theorem sample_nonneg (h : e.ready i k N) {g : Word B N → ℝ}
    (hg : ∀ x, g x ∈ Set.Icc 0 1) :
    sample e (i+k+1) (box N) g = sample e i (box (combine N (extent m k))) (fold e i k g) := by
  unfold sample
  refine e.later i (fun w => g (e.view (i+k+1) N w))
    (fun w => fold e i k g (e.view i (combine N (extent m k)) w)) (fun _ => hg _) (fun _ =>
    ⟨Law.mean_nonneg _ (fun _ => (hg _).1),Law.mean_le _ (fun _ => (hg _).2)⟩) ?_
  intro σ u hu
  have he := predict (show Covered e.book e.rules e.read e.level i k N from h) e.order σ
    (fun w x => u w * g x) (fun x y he => by rw [hu x y he])
  simp only [Law.mean_const_mul] at he
  exact he

theorem sample_fold (h : e.ready i k N) {g : Word B N → ℝ} (hg : ∀ x, |g x| ≤ 1) :
    sample e (i+k+1) (box N) g = sample e i (box (combine N (extent m k))) (fold e i k g) := by
  let f (x) := max (g x) 0
  let u (x) := max (-g x) 0
  have hf (x) : f x ∈ Set.Icc 0 1 := ⟨le_max_right _ _,
    max_le ((le_abs_self _).trans (hg x)) zero_le_one⟩
  have hu (x) : u x ∈ Set.Icc 0 1 := ⟨le_max_right _ _,
    max_le ((neg_le_abs _).trans (hg x)) zero_le_one⟩
  have he : g = fun x => f x - u x := funext fun _ => (max_zero_sub_max_neg_zero_eq_self _).symm
  have hh := congrArg₂ (· - ·) (sample_nonneg h hf) (sample_nonneg h hu)
  rw [he]
  simpa only [sample,fold,Law.mean_sub,mul_sub,sum_sub_distrib] using hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision
end
