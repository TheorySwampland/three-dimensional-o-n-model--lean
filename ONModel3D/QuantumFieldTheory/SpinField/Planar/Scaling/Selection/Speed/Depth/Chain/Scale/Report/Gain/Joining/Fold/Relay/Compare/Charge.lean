module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Local.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Template.Joint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Weight a correction of the external menu by its own marginal while testing against the original insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Compare

open Finset PowerSeries WordJet TreeJet
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {S : Finset Site}
    {Q : Model (↥S → A)} {T : Kernel (↥S → A) J} {P : Kernel (↥S → A) I}
    {k n : ℕ} {r δ η M H ε : ℝ} {v f : J → Direction} {X : I → Direction}

theorem fee (T : Kernel (↥S → A) J) (P : Kernel (↥S → A) I)
    (f : J → Direction) (hX : ∀ i, testNorm k r (X i) ≤ H) :
    Q.fare (T.join P) k r (fun b => f b.1*X b.2) ≤ Q.fare T k r f * H := by
  rw [Model.fare,Fintype.sum_prod_type,Model.fare,sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [← Q.left T P j,sum_mul,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((map_mul_le_mul _ _ _).trans
    (mul_le_mul_of_nonneg_left (hX i) (apply_nonneg ..))) (Q.charge_nonneg ..)

theorem correction (h : Q.Faithful (T.join P) k r δ η)
    (hd : 0 ≤ δ) (hM : 0 ≤ M) (hH : 0 ≤ H)
    (hv : ∀ j, testNorm k r (v j) ≤ M) (hf : ∀ j, testNorm k r (f j) ≤ M)
    (hX : ∀ i, testNorm k r (X i) ≤ H) (he : Q.fare T k r (f-v) ≤ ε) :
    testNorm k r (Q.law (report T v * report P X) - Q.law (report T f * report P X)) ≤
      ((1+δ)*ε + 2*η*M)*H := by
  rw [← neg_sub,map_neg_eq_map,report_mul,report_mul]
  refine (h.change _ _ (K := (M+M)*H) (by positivity) ?_).trans ?_
  · intro y
    rw [← sub_mul]
    exact (map_mul_le_mul ..).trans
      (mul_le_mul ((map_sub_le_add ..).trans (add_le_add (hf _) (hv _)))
        (hX _) (apply_nonneg ..) (by positivity))
  have hw : (fun b : J × I => f b.1*X b.2) - (fun b => v b.1*X b.2) =
      (fun b => (f-v) b.1*X b.2) := by
    funext b
    rw [Pi.sub_apply,Pi.sub_apply,sub_mul]
  rw [hw]
  exact (add_le_add (mul_le_mul_of_nonneg_left
    ((fee T P (f-v) hX).trans (mul_le_mul_of_nonneg_right he hH)) (by positivity)) le_rfl).trans_eq
      (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Compare
end
