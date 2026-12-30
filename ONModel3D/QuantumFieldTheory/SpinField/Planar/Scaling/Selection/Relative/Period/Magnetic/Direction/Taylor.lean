module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Scale.Natural
public import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Positivity

/-! Peel one argument from the symmetric Taylor series of an
analytic reading. The resulting analytic operator gives an exact
first difference, including at a nonzero center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Direction

open Strip Filter
open scoped Topology ENNReal

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} {x : X} {n : ℕ}

def divided (f : X → Y) (x : X) : FormalMultilinearSeries ℝ X Y :=
  fun n => (n.factorial:ℝ)⁻¹ • iteratedFDeriv ℝ n f x

variable [CompleteSpace Y]

omit [CompleteSpace Y] in
private theorem cancel_sum (n : ℕ) (y : Y) :
    (n.factorial:ℝ)⁻¹ • (∑ _ : Equiv.Perm (Fin n), y) = y := by
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ (by positivity)]

theorem has_divided (hf : AnalyticAt ℝ f x) : HasFPowerSeriesAt f (divided f x) x := by
  obtain ⟨p,r,hp⟩ := hf
  have hn (i) : ‖divided f x i‖ ≤ ‖p i‖ := by
    rw [divided,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity)]
    exact derivative_bound hp.hasFPowerSeriesAt i
  have he (i) (u : X) : divided f x i (fun _ => u) = p i (fun _ => u) := by
    rw [divided,_root_.smul_apply,hp.iteratedFDeriv_eq_sum_of_completeSpace]
    exact cancel_sum i _
  refine ⟨r,hp.r_le.trans (FormalMultilinearSeries.radius_le_of_le hn),hp.r_pos,fun {y} hy => ?_⟩
  simp_rw [he]
  exact hp.hasSum hy

private theorem symmetric (hf : AnalyticAt ℝ f x) (v : Fin n → X)
    (σ : Equiv.Perm (Fin n)) : divided f x n (v ∘ σ) = divided f x n v := by
  rw [divided,_root_.smul_apply,_root_.smul_apply,
    hf.contDiffAt.iteratedFDeriv_comp_perm]

private theorem head (hf : AnalyticAt ℝ f x) (v : Fin n → X) (a : X) :
    (divided f x).shift n v a = divided f x (n+1) (Fin.cons a v) := by
  rw [FormalMultilinearSeries.shift,ContinuousMultilinearMap.curryRight_apply,Fin.snoc_eq_cons_rotate]
  exact symmetric hf (Fin.cons a v) (finRotate _)

private theorem shift_symmetric (hf : AnalyticAt ℝ f x) (v : Fin n → X)
    (σ : Equiv.Perm (Fin n)) :
    (divided f x).shift n (v ∘ σ) = (divided f x).shift n v := by
  let τ := (finSuccEquiv n).trans ((Equiv.optionCongr σ).trans (finSuccEquiv n).symm)
  ext a
  have ht : (Fin.cons a v : Fin (n+1) → X) ∘ τ = Fin.cons a (v ∘ σ) := by
    funext i
    cases i using Fin.cases <;> simp [τ]
  rw [head hf,head hf,← ht,symmetric hf]

private theorem shifted_tensor (hf : AnalyticAt ℝ f x) {H : X → X →L[ℝ] Y}
    (hH : HasFPowerSeriesAt H (divided f x).shift x) (v : Fin n → X) (a : X) :
    tensor H x (List.ofFn v) a = tensor f x (a :: List.ofFn v) := by
  obtain ⟨r,hr⟩ := hH
  have he : tensor H x (List.ofFn v) = (divided f x).shift n v := by
    rw [tensor_ofFn,hr.iteratedFDeriv_eq_sum_of_completeSpace]
    have h (σ : Equiv.Perm (Fin n)) :
        (divided f x).shift n (fun i => v (σ i)) = (divided f x).shift n v :=
      shift_symmetric hf v σ
    simp_rw [h]
    exact cancel_sum n _
  rw [he,head hf,← List.ofFn_cons,tensor_ofFn]
  rfl

theorem difference (hf : AnalyticAt ℝ f x) :
    ∃ H : X → X →L[ℝ] Y, AnalyticAt ℝ H x ∧ (f =ᶠ[𝓝 x] fun y => f x + H y (y-x)) ∧
      ∀ a l, tensor (fun y => H y a) x l = tensor f x (a :: l) := by
  obtain ⟨r,hr⟩ := has_divided hf
  let p := divided f x
  let H := fun y => p.shift.sum (y-x)
  have ht : r ≤ p.shift.radius := by rw [FormalMultilinearSeries.radius_shift]; exact hr.r_le
  have hH : HasFPowerSeriesOnBall H p.shift x r := by
    have h := ((p.shift.hasFPowerSeriesOnBall (hr.r_pos.trans_le ht)).mono hr.r_pos ht).comp_sub x
    rw [zero_add] at h
    exact h
  have he : p.shift.unshift (f x) = p := by
    funext m
    cases m with
    | zero =>
      ext v
      exact (hr.coeff_zero v).symm
    | succ m => exact (continuousMultilinearCurryRightEquiv' ℝ m X Y).symm_apply_apply (p (m+1))
  have h := hH.unshift (z := f x)
  rw [he] at h
  refine ⟨H,hH.analyticAt,?_,fun a l => ?_⟩
  · filter_upwards [Metric.eball_mem_nhds x hr.r_pos] with y hy using hr.unique h hy
  · rw [← List.ofFn_get l]
    exact (tensor_target hH.analyticAt (ContinuousLinearMap.apply ℝ Y a) _).trans
      (shifted_tensor hf hH.hasFPowerSeriesAt l.get a)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Direction
end
