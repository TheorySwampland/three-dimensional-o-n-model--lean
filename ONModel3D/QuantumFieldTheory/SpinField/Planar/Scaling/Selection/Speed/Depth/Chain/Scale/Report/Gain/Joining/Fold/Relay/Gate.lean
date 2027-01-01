module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Pass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Start a retained inner column at its own ring with a uniform reference mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay

open Finset PowerSeries WordJet TreeJet
open Network Critical NonGaussian MeasureTheory
open Network.Flow.Mark (Book)
open scoped Classical

variable {A κ : Type} [Fintype A] [Fintype κ]
    {V : Finset Site} {S : System (↥V → A) κ}
    {d : Fee κ} {i j m n : ℕ} {z : ℝ}
    {X O : (↥V → A) → Direction}

attribute [local instance] Panel.finite

variable {P T : Panel (↥V → A)} {f : P.I → Direction}

theorem Fee.budget (d : Fee κ) (a : κ) : d.u.M ≤ d.B := by
  have hw := d.u.first.trans d.level
  have hc : 1 ≤ (Fintype.card κ:ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨a⟩ : 0 < Fintype.card κ)
  have hi := le_mul_of_one_le_left (sq_nonneg d.W) hc
  have ht : d.W ≤ d.W^2 := by
    rw [sq]
    exact le_mul_of_one_le_right (zero_le_one.trans hw) hw
  exact d.level.trans (ht.trans (hi.trans ((le_add_of_nonneg_left (by norm_num)).trans d.grow)))

namespace Pass

variable (h : Pass S d j P T) (a : κ)
include h

theorem seed :
    ∃ f, T.Tracked S d 1 (S.inside j a) f ∧ T.charge.mass d.k d.r f ≤ d.u.M := by
  have ht := d.u.tuning
  have he := (h.measured.column a).predict (h.measured.assigned a)
    ht.narrow.1.le ht.narrow.2 d.small
  have hi := h.measured.inside a
  change display id (S.slots j) (Cut.Program.word {S.inside j a}) = _ at hi
  rw [S.single] at hi
  rw [hi]
  have hb := ht.inner.trans (d.budget a)
  refine ⟨_,he.mono (Set.Subset.refl _) (by rw [pow_one]; exact hb) ?_,
    (T.charge.mean_bound he.bound).trans ht.inner⟩
  rw [Nat.cast_one,mul_one,pow_one,mul_left_comm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ hb) d.small
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left
    (zero_le_one.trans ht.cap) (by norm_num : (1:ℝ) ≤ 3)) (zero_le_one.trans ht.weight)

theorem inverse (a b : κ) : testNorm d.k d.r (S.inverse j a b) ≤ 5 :=
  (h.measured.fixed a b).1

end Pass

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay
end
