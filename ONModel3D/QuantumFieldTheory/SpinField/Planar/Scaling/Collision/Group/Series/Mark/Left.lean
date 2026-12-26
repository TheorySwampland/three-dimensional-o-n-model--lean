module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Series.Definition

/-! Mark one positive vertical arrow. Inserting the marked copy is an
injection, and configurations outside its range have multiplicity zero.
The factorial cancellation works for signed rates as well. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group

open StatisticalMechanics.PhaseDiagram
open XY.Current (lower_weight falling_single ratePower_single)
open NonGaussian.Bridge.Sector (restore_single)

variable {I : Type} [Fintype I] [DecidableEq I] {v : I → ℝ} {F : Payoff I}

namespace SummableAt

private theorem marked_sum (hF : SummableAt v F) (i : I) :
    HasSum (fun m : Counts I =>
      rate v m * ((m.1 i : ℝ) * F (m.1 - Pi.single i 1) m.2)) (v i * mix v F) := by
  let ins (m : Counts I) : Counts I := (m.1 + Pi.single i 1, m.2)
  have hi : Function.Injective ins := by
    intro m n h
    obtain ⟨ha, hb⟩ := Prod.mk.inj h
    exact Prod.ext (add_right_cancel ha) hb
  apply (hi.hasSum_iff ?_).mp
  · refine ((Summable.hasSum hF).mul_left (v i)).congr_fun fun m => ?_
    have hw := lower_weight v m.1 (Pi.single i 1)
    rw [falling_single, ratePower_single] at hw
    have he : m.1 + Pi.single i 1 - Pi.single i 1 = m.1 :=
      funext fun _ => Nat.add_sub_cancel _ _
    simp only [Function.comp_apply, ins, rate, he]
    linear_combination (XY.Current.weight v m.2 * F m.1 m.2) * hw
  · intro m hm
    have hz : m.1 i = 0 := by
      by_contra hn
      exact hm ⟨(m.1 - Pi.single i 1, m.2), Prod.ext (restore_single hn) rfl⟩
    rw [hz, Nat.cast_zero, zero_mul, mul_zero]

theorem mark_left (hF : SummableAt v F) (i : I) :
    SummableAt v (fun a b => (a i : ℝ) * F (a - Pi.single i 1) b) :=
  (marked_sum hF i).summable

theorem mix_mark_left (hF : SummableAt v F) (i : I) :
    mix v (fun a b => (a i : ℝ) * F (a - Pi.single i 1) b) = v i * mix v F :=
  (marked_sum hF i).tsum_eq

end SummableAt
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group
