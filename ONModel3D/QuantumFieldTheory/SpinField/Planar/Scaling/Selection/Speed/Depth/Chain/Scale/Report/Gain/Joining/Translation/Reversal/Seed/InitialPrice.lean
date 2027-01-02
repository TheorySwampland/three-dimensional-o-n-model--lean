module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Restriction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Terminal
import Mathlib.Tactic.Linarith

/-! When the initial price is reduced, the whole spent-width schedule lies below the original one. Both start from the same physical graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Network Network.Flow MeasureTheory
open scoped Classical
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Acceleration.Start (Channel width_lower width_upper width_zero)
variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ χ : Wide} {B C : ℝ} {X : Finset Site} {n k m j l : ℕ}
    (D : Record F W η χ B X) (E : Record F W η θ C X)
    (hθ : θ.val ≤ χ.val) (hg : E.graph = D.graph)
    (hr : ∀ a : Wide, η.val ≤ a.val → a.val ≤ θ.val → E.run a = D.run a)
set_option maxHeartbeats 800000

include hθ in
theorem lower_level (hk : k ≤ n) : (E.level n k).val ≤ (D.level n k).val := by
  refine max_le_max le_rfl ?_
  let m := max n X.card
  have h := mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (hk.trans (le_max_left n X.card)) : (k:ℝ) ≤ (m:ℝ))
    (div_nonneg (sub_nonneg.mpr hθ) (Nat.cast_nonneg m))
  have hl : (m:ℝ) * ((χ.val-θ.val)/(m:ℝ)) ≤ χ.val-θ.val := by
    by_cases hm : m = 0
    · rw [hm,Nat.cast_zero,zero_mul]
      exact sub_nonneg.mpr hθ
    exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm)).le
  change θ.val - k * ((θ.val-η.val)/(m:ℝ)) ≤ χ.val - k * ((χ.val-η.val)/(m:ℝ))
  simp only [div_eq_mul_inv] at h hl ⊢
  linarith only [h,hl]

include hg in
theorem atom_price (a : Wide) (w : W) : E.atom a w = D.atom a w := by
  rw [atom,atom,hg]

include hg in
theorem price_relax (hk : k < n) (x : N W) :
    D.lower (D.lower_level E hθ (show k+1 ≤ n from hk)) ((D.operation n).relax k x) =
      (E.operation n).relax k (D.lower (D.lower_level E hθ hk.le) x) := by
  apply N.ext
  intro f
  let L := fun y => N.eval W (D.lower (D.lower_level E hθ (show k+1 ≤ n from hk))
    ((D.operation n).relax k y)) f
  let J := fun y => N.eval W ((E.operation n).relax k
    (D.lower (D.lower_level E hθ hk.le) y)) f
  have hL : Tested L := by
    simp only [L,operation,lower,pass,N.eval_push]
    exact ⟨_,fun _ => rfl⟩
  have hJ : Tested J := by
    simp only [J,operation,lower,pass,N.eval_push]
    exact ⟨_,fun _ => rfl⟩
  refine congrFun (D.tested_point (a := D.level n k) hL hJ fun w => ?_) x
  unfold L J
  rw [D.relax_atom hk,D.lower_atom,D.lower_atom,← D.atom_price E hg,← D.atom_price E hg,
    E.relax_atom hk]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
