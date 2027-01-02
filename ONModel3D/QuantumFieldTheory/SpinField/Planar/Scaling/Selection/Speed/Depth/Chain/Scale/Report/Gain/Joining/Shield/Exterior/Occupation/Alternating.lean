module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Valuation.Inversion
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Taking the mixed difference of a sum over available addresses spends exactly one difference at the selected address. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar

open Finset
open Scaling.Equator.Quiet.Level.Refined.Valuation (alternating alternating_insert alternating_congr)
open scoped Classical
variable {I : Type} {A : Finset I} {f g : Finset I → ℝ}

theorem alt_add :
    alternating (fun S => f S + g S) A = alternating f A + alternating g A := by
  simp only [alternating,mul_add,sum_add_distrib]

theorem alt_sub :
    alternating (fun S => f S - g S) A = alternating f A - alternating g A := by
  simp only [alternating,mul_sub,sum_sub_distrib]

theorem alt_sum {J : Type} (V : Finset J) (P : J → Finset I → ℝ) (A : Finset I) :
    alternating (fun S => ∑ i ∈ V, P i S) A =
      ∑ i ∈ V, alternating (P i) A := by
  simp only [alternating,mul_sum]
  rw [sum_comm]

theorem alt_present [DecidableEq I] {i : I} (hi : i ∈ A) (f : Finset I → ℝ) :
    alternating (fun S => if i ∈ S then f S else 0) A =
      alternating (fun S => f (insert i S)) (A.erase i) := by
  conv_lhs => rw [← insert_erase hi,alternating_insert _ (notMem_erase _ _)]
  refine alternating_congr fun S hs => ?_
  simp only [ite_eq_left (mem_insert_self _ _),ite_eq_right (notMem_mono hs (notMem_erase _ _)),
    sub_zero]

theorem alt_available [DecidableEq I] (A : Finset I) (P : I → Finset I → ℝ) :
    alternating (fun S => ∑ i ∈ S, P i S) A =
      ∑ i ∈ A, alternating (fun S => P i (insert i S)) (A.erase i) := by
  have he (S : Finset I) (hs : S ⊆ A) :
      ∑ i ∈ S, P i S = ∑ i ∈ A, if i ∈ S then P i S else 0 := by
    rw [← sum_filter]
    exact sum_congr (by ext i; rw [mem_filter]; exact ⟨fun h => ⟨hs h,h⟩,And.right⟩)
      (fun _ _ => rfl)
  refine (alternating_congr he).trans ?_
  rw [alt_sum A (fun i S => if i ∈ S then P i S else 0)]
  exact sum_congr rfl fun i hi => alt_present hi (P i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
