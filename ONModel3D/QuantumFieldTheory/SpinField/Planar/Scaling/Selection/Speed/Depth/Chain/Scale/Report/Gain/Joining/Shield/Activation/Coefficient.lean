module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Pairing.Derivative

/-! Allow an arbitrary active seed. Shifting the filtration before
differentiation gives the coefficient estimate directly in terms
of the norm of that seed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation

open Acceleration.Start

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {n l k : ℕ} {D : Operation G} {T : ℕ → ℕ → G →ₗ[ℝ] ℝ}
    {cut : ℕ → Submodule ℝ G} {B C : ℝ}

theorem price (h : D.Paired k T) (he : D.Expense (n+k) C) (hl : D.Local cut)
    (x : G) (hx : x ∈ cut l) (hb : 0 ≤ B)
    (ht : ∀ y ∈ cut (l+k), |T k 0 y| ≤ B * ‖y‖) :
    |T 0 k x| ≤ B * ‖x‖ * coefficient (4*C) n k := by
  let S := fun j => cut (l+j)
  have hs : D.Local S := {
    relax i j y hy := hl.relax i (l+j) y hy
    insert i m j y hy := hl.insert i m (l+j) y hy }
  let P : ℝ [×0]→L[ℝ] G := ContinuousMultilinearMap.constOfIsEmpty ℝ _ x
  have hp : P 0 ∈ S 0 := hx
  have hp' : ∀ y ∈ S (0+k), |T k 0 y| ≤ B * ‖y‖ := by simpa only [S,Nat.zero_add] using ht
  have hh := Pairing.derivative_bound h he hs P 0 hp hb hp'
  simpa only [P,ContinuousMultilinearMap.norm_constOfIsEmpty,
    ContinuousMultilinearMap.constOfIsEmpty_apply,Fintype.prod_empty,mul_one] using hh

end Activation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
