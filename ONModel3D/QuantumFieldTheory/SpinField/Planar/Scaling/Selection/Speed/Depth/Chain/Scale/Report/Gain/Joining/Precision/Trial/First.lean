module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Fold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Cells

/-! At the initial layer lift signed letter tests to the full
private atoms. The fixed kernel of the first layer is used before
any corrected row enters the calculation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision

open Finset Growth
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open scoped Classical

variable {B D U : Type} [Fintype B] [Fintype U] {m r N : ℕ} {e : Experiment B m}

private theorem first_nonneg {v : Private.Frame e D U r} (h : v.Full N) {g : Word U N → ℝ}
    (hg : ∀ x, g x ∈ Set.Icc 0 1) :
    (∑ w, e.mass w * g (v.output N w)) =
      ∑ w, e.mass w * (Law.array (v.localLaw N w)).mean g := by
  obtain ⟨a⟩ := h
  refine v.initial _ _ (fun _ => hg _) (fun _ =>
    ⟨Law.mean_nonneg _ (fun _ => (hg _).1),Law.mean_le _ (fun _ => (hg _).2)⟩) ?_
  intro σ u hu
  have he := predict_row a σ (fun w x => u w * g x)
    (fun x y he => by rw [hu x y he])
  simp only [Law.mean_const_mul] at he
  exact he

theorem first_row {v : Private.Frame e D U r} (h : v.Full N) {g : Word U N → ℝ}
    (hg : ∀ x, |g x| ≤ 1) :
    (∑ w, e.mass w * g (v.output N w)) =
      ∑ w, e.mass w * (Law.array (v.localLaw N w)).mean g := by
  let f (x) := max (g x) 0
  let u (x) := max (-g x) 0
  have hf (x) : f x ∈ Set.Icc 0 1 := ⟨le_max_right _ _,
    max_le ((le_abs_self _).trans (hg x)) zero_le_one⟩
  have hu (x) : u x ∈ Set.Icc 0 1 := ⟨le_max_right _ _,
    max_le ((neg_le_abs _).trans (hg x)) zero_le_one⟩
  have he : g = fun x => f x - u x := funext fun _ => (max_zero_sub_max_neg_zero_eq_self _).symm
  have hh := congrArg₂ (· - ·) (first_nonneg h hf) (first_nonneg h hu)
  rw [he]
  simpa only [Law.mean_sub,mul_sub,sum_sub_distrib] using hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision
end
