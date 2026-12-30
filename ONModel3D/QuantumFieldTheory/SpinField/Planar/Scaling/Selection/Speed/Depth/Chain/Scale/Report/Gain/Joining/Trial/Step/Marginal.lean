module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Step.Path
import Mathlib.Tactic.Linarith

/-! Quantify the mass lost by keeping only readings below twice the reference density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial

open Finset
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Reflect.Trial (payment payment_mono payment_add payment_scale payment_sum)
open scoped Classical

variable {Ω Θ V I : Type} [Fintype Ω] [Fintype Θ] {R : ℕ}
    {θ : Law Θ} {T : Θ → Pairing V Ω R}
    {ξ : Word V (8*R) → Word V (8*R) → ℝ} {F G : Θ → Ω → Ω → ℝ}

variable [Fintype V] {W : Type}

/-- Mass of a single local reading on the first output record. -/
def marginal [DecidableEq W] (θ : Law Θ) (T : Θ → Pairing V Ω R)
    (ξ : Word V (8*R) → Word V (8*R) → ℝ) (X : Ω → W) (u : W) : ℝ :=
  cost θ T ξ fun _ x _ => if X x = u then 1 else 0

theorem marginal_sum [DecidableEq W] [Fintype W] (θ : Law Θ) (T : Θ → Pairing V Ω R)
    (ξ : Word V (8*R) → Word V (8*R) → ℝ) (X : Ω → W) (g : W → ℝ) :
    (∑ u, marginal θ T ξ X u * g u) = cost θ T ξ (fun _ x _ => g (X x)) := by
  let A := fun (u : W) (_ : Θ) x (_ : Ω) => g u * (if X x = u then 1 else 0)
  have he (u : W) : marginal θ T ξ X u * g u = cost θ T ξ (A u) := by
    rw [mul_comm,marginal]
    exact (cost_scale θ T ξ (g u) _).symm
  simp_rw [he]
  rw [← cost_sum θ T ξ univ A]
  simp only [A,mul_ite,mul_zero,mul_one,sum_ite_eq,mem_univ,ite_true]

/-- Flag an observation whose marginal density exceeds twice its allowance. -/
def alarm (a b : ℝ) : ℝ := if a ≤ 2*b then 0 else 1

theorem alarm_nonneg (a b : ℝ) : 0 ≤ alarm a b := ite_nonneg le_rfl zero_le_one

theorem alarm_one (a b : ℝ) : alarm a b ≤ 1 := by
  unfold alarm
  split
  · exact zero_le_one
  exact le_rfl

theorem alarm_cost [Fintype W] (a b : W → ℝ) {E : ℝ}
    (h : ∀ g : W → ℝ, (∀ w, 0 ≤ g w) → (∀ w, g w ≤ 1) →
      ∑ w, a w * g w ≤ (∑ w, b w * g w) + E) :
    ∑ w, a w * alarm (a w) (b w) ≤ 2*E := by
  let g := fun w => alarm (a w) (b w)
  have he := h g (fun _ => alarm_nonneg _ _) (fun _ => alarm_one _ _)
  have hf : 2*(∑ w, b w * g w) ≤ ∑ w, a w * g w := by
    rw [mul_sum]
    refine sum_le_sum fun w _ => ?_
    unfold g alarm
    split
    · simp only [mul_zero,le_refl]
    next hw =>
      rw [mul_one,mul_one]
      exact le_of_not_ge hw
  change ∑ w, a w * g w ≤ _
  linarith only [he,hf]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial
end
