module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin.Perturb
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Tactic.Positivity

/-! A single unweighted correction serves every sufficiently small
discount. Its existence and its discounted bound are separate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin

open Filter Meet.Green Meet.Resolvent
open Chain.Scale.Report.Gain.Carrier.Recursion
open scoped Classical

variable {H E X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : H →L[ℝ] H} {P : H →L[ℝ] X} {ρ C : ℝ}
    {M : Mode T (ContinuousLinearMap.id ℝ H) P ρ C} {F : E →L[ℝ] H} {R : H →L[ℝ] E}
    {n : ℕ} {W : ℤ → ℕ → E →L[ℝ] E}
    {γ : ℝ} {A : Source X E n →L[ℝ] Source X E n}

def inverse (A : Source X E n →L[ℝ] Source X E n) : Source X E n →L[ℝ] Source X E n :=
  if h : ∃ B : Source X E n →L[ℝ] Source X E n, ∀ f, A (B f) = f then h.choose else 0

theorem inverse_eq [CompleteSpace E] [CompleteSpace X]
    (h : ‖1 - conjugate γ A‖ ≤ 1/2) (f : Source X E n) : A (inverse A f) = f := by
  have hi : ∃ B : Source X E n →L[ℝ] Source X E n, ∀ f, A (B f) = f := by
    obtain ⟨Q,hQ,_⟩ := Reference.Boundary.correction (conjugate γ A)
      (ContinuousLinearMap.id ℝ _) (by rw [ContinuousLinearMap.comp_id]; exact h)
    refine ⟨(tilt X E (interval n) γ).comp (Q.comp (tilt X E (interval n) (-γ))),fun y => ?_⟩
    have he := congrArg (tilt X E (interval n) γ) (hQ (tilt X E (interval n) (-γ) y))
    simpa only [conjugate,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
      tilt_reverse] using he
  rw [inverse,dite_eq_left hi]
  exact hi.choose_spec f

theorem inverse_bound [CompleteSpace E] [CompleteSpace X]
    (h : ‖1 - conjugate γ A‖ ≤ 1/2) (f : Source X E n) :
    ‖tilt X E (interval n) (-γ) (inverse A f)‖ ≤ 2 * ‖tilt X E (interval n) (-γ) f‖ := by
  have hu := factor_two _ h (tilt X E (interval n) (-γ) (inverse A f))
  simpa only [conjugate,ContinuousLinearMap.comp_apply,tilt_reverse,inverse_eq h] using hu

variable {σ : Type*} {l : Filter σ} {K : σ → ℕ} {c L : ℝ}
    {V : σ → ℤ → ℕ → E →L[ℝ] E}

/-- The inverse is available for each fixed discount at all late visits. -/
theorem eventually_near (M : Mode T (ContinuousLinearMap.id ℝ H) P ρ C)
    (h : Moving l K V (kernel T F R) c L)
    (hγ : 0 < γ) (hρ : γ < ρ) (hC : 0 ≤ C) (hc : γ < c) :
    ∀ᶠ s in l, ‖1 - conjugate γ (adjust M F R (V s) (K s))‖ ≤ 1/2 := by
  have hp := coeffCost_pos (P := P) (F := F) (R := R) hγ hρ hC
  let δ := (1/2) / coeffCost γ ρ C P F R
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [delay_close h hγ.le hc hδ] with s hs
  exact (near hγ hρ hC hδ.le hs).trans_eq (div_mul_cancel₀ _ hp.ne')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin
end
