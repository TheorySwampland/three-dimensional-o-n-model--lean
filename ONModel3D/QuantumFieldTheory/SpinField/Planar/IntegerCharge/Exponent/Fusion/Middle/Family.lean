module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window.Cost
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Book
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Budget

/-! Choose a kernel for each pair of positive endpoint radii. At all
other radii the zero kernel satisfies the same diagonal bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle

open Scaling Scaling.Collision
open Estimate (Pair Book)
open Ordered (Shape Budget)
open Window (Item Bounded bill Comparison)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α H M : ℝ}
    {P Q : Pair}

theorem family (h : Quad.Data ν S z μ Δ α) {C : ℝ} (hb : Book ν z Δ α C)
    (hB : Budget Δ α H C M) (hP : Shape H P) (hQ : Shape H Q) :
    ∃ G : Table H, Family ν z μ Δ α H M P Q G := by
  have hex (p q : ℝ) : ∃ K : Item H → Item H → ℝ, Bounded (bill μ Δ H M) K ∧
      (0 < p → 0 < q → Comparison ν z Δ α H M p q P Q K) := by
    by_cases hpq : 0 < p ∧ 0 < q
    · obtain ⟨K,hK,hc⟩ := Window.kernel h hb hB hP hQ hpq.1 hpq.2
      exact ⟨K,hK,fun _ _ => hc⟩
    refine ⟨fun _ _ => 0, ⟨?_, fun _ _ => rfl, Window.bill_nonneg μ Δ H M⟩,
      fun hp hq => (hpq ⟨hp,hq⟩).elim⟩
    intro J _ x c
    simp
  choose G hG hc using hex
  exact ⟨G,hG,hc⟩

theorem acquire (h : Quad.Data ν S z μ Δ α) (hH : 1 ≤ H)
    (hP : Shape H P) (hQ : Shape H Q) :
    ∃ (M : ℝ) (G : Table H), Family ν z μ Δ α H M P Q G := by
  obtain ⟨C,hb⟩ := Estimate.book h
  obtain ⟨M,hB⟩ := Ordered.budget h hb hH
  exact ⟨M,family h hb hB hP hQ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle
