module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Union.Parallel

/-! A completed component is evaluated at the original lower width. Its observation may retain private labels or forget them. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation.Record

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested swap)
open Acceleration.Start (Channel damp width_step width_lower width_upper price_damp)
open Slot (price price_pos)

variable {κ W U V : Type} [MeasurableSpace W] [MeasurableSpace U] [MeasurableSpace V]
    {F : Frame κ} {η θ : Wide} {B C K : ℝ} {X Y Z : Finset Site}
    {n k p q : ℕ} {D : Record F W η θ B X} {E : Record F U η θ C Y}
    {R : Record F V η θ K Z} {a b : Wide}

namespace Union

variable (D) {A : Type} [MeasurableSpace A] (L : Channel W A K)

def terminal (n k : ℕ) : Channel W A K where
  run x := damp F ((D.level n k).val-η.val) (D.graph x) • L.run x
  test f := by
    simp only [map_smul,_root_.smul_apply,smul_eq_mul]
    exact ((Acceleration.Start.measurable_damp _ _).comp D.measured).mul (L.test f)
  nonneg := L.nonneg
  cost x := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (Acceleration.Start.damp_bound F (sub_nonneg.mpr (width_lower ..)) _)).trans (L.cost x)

theorem terminal_atom (n k : ℕ) (x : W) :
    (terminal D L n k).push (D.atom (D.level n k) x) =
      Slot.price F η.val (D.graph x) • L.run x := by
  rw [atom,map_smul,Channel.push_dirac,terminal,smul_smul,price_damp,sub_sub_cancel]

theorem terminal_shift (hk : k+q ≤ n) (x : N W) :
    (terminal D L n (k+q)).push (D.shift n q x) = (terminal D L n k).push x := by
  apply N.ext
  intro f
  let P := fun y => N.eval A ((terminal D L n (k+q)).push (D.shift n q y)) f
  let Q := fun y => N.eval A ((terminal D L n k).push y) f
  have hP : Tested P := by
    simp only [P,Channel.push_eval,shift,N.eval_push]
    exact ⟨_,fun _ => rfl⟩
  have hQ : Tested Q := ⟨_,fun _ => rfl⟩
  refine congrFun (D.tested_point (a := D.level n k) hP hQ fun w => ?_) x
  unfold P Q
  rw [D.shift_atom hk,terminal_atom,terminal_atom]

def pair (A P : Type) [MeasurableSpace A] [MeasurableSpace P] :
    N A →ₗ[ℝ] N P →ₗ[ℝ] N (A × P) where
  toFun x := (N.product x).toLinearMap
  map_add' x y := by
    ext1 z
    change N.product (x+y) z = N.product x z + N.product y z
    rw [map_add,_root_.add_apply]
  map_smul' c x := by
    ext1 y
    change N.product (c • x) y = c • N.product x y
    rw [map_smul,_root_.smul_apply]

end Union
end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
