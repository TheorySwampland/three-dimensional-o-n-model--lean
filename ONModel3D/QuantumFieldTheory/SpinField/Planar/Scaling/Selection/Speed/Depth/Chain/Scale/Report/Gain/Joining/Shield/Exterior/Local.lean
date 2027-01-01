module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Difference

/-! A region of tests stable under every full insertion has no boundary correction when the generators agree there. The criterion can be applied separately at each support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior

open Finset
open Precision.Shuffle (splitAt)
open scoped Classical

variable {E G : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup G] [Module ℝ G]
    (D : ℕ → E →ₗ[ℝ] E) (L : ℕ → G →ₗ[ℝ] G)
    (A : G →ₗ[ℝ] E)

theorem restricted {P : G → Prop}
    (hs : ∀ i x, P x → P (L i x))
    (he : ∀ i x, P x → D i (A x) = A (L i x))
    (n : ℕ) (hn : 0 < n) (x : G) (hx : P x) : change D L A n x = 0 := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    cases n with
    | zero => exact (Nat.lt_irrefl _ hn).elim
    | succ n =>
      rw [change,LinearMap.smul_apply,LinearMap.sum_apply]
      refine (congrArg (_ • ·) (sum_eq_zero (fun i _ => ?_))).trans (smul_zero _)
      rw [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply]
      by_cases hi : n-i = 0
      · rw [hi,change,sub_eq_zero]
        exact he i x hx
      rw [ih (n-i) (by omega) (by omega) x hx,
        ih (n-i) (by omega) (by omega) _ (hs i x hx),map_zero,sub_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior
end
