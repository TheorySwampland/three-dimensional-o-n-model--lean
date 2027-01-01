module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Empty

/-! A vacuum with no outgoing kernel produces exactly the constant term of the inverse expansion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation.Route.Trace

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Placement (empty price_empty)
open Activation.Record (activation vacuum)
open Precision.Shuffle (advance splitAt)

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ} {η θ : Wide}
    {B : ℝ} {X : Finset Site} {D : Record F W η θ B X}
    {n l k j : ℕ} {x : ℕ → N W} {w : W}

def Quiet (D : Record F W η θ B X) (w : W) : Prop :=
  ∀ a : Wide, η.val ≤ a.val → a.val ≤ θ.val → ∀ i, D.run a i w = 0

theorem Quiet.insert (h : Quiet D w) (hn : 0 < n) (i : ℕ) :
    (D.operation n).insert 0 i (D.atom θ w) = 0 := by
  have he : D.level n 0 = θ := Acceleration.Start.width_zero ..
  rw [← congrArg (fun a => D.atom a w) he,D.insert_atom hn,h (D.level n (0+1)) (Acceleration.Start.width_lower ..)
    (Acceleration.Start.width_upper ..),smul_zero]

theorem Quiet.history (h : Quiet D w)
    (hx : x 0 = D.atom θ w) (hx' : ∀ l, x (l+1) = 0)
    (hk : k ≤ n) (hm : 0 < l+k+j) :
    D.history x n l k j = 0 := by
  induction k generalizing j with
  | zero =>
    simp only [Record.history]
    split
    · rename_i h₀
      subst j
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega)
      exact hx' _
    rfl
  | succ k ih =>
    rw [Record.history,advance,ih (j := j+1) (by omega) (by omega),map_zero,smul_zero,zero_add]
    apply sum_eq_zero
    intro i _
    change (D.operation n).insert k i (D.history x n l k (j-i)) = 0
    by_cases hpos : 0 < l+k+(j-i)
    · rw [ih (by omega) hpos,map_zero]
    have he : j-i = 0 := by omega
    have hl : l = 0 := by omega
    have hk₀ : k = 0 := by omega
    subst k l
    rw [he]
    simpa [Record.history,hx] using h.insert (by omega : 0 < n) i

theorem Quiet.reverse (h : Quiet D w) (hx : x 0 = D.atom θ w)
    (hx' : ∀ l, x (l+1) = 0) (hn : 0 < n) :
    D.reverse x n = 0 := by
  simp only [Record.reverse,Precision.Shuffle.coefficient,Precision.Shuffle.final,
    Precision.Shuffle.evaluate,one_pow,one_smul,splitAt]
  refine sum_eq_zero fun l hl => sum_eq_zero fun k hk => ?_
  have := mem_range.mp hk
  have := mem_range.mp hl
  rw [h.history hx hx' (by omega : k ≤ n)
    (by omega : 0 < l + k + (n-l-k)),map_zero,smul_zero]

theorem reverse_zero (D : Record F W η θ B X) (hx : x 0 = D.atom θ w) :
    D.reverse x 0 = D.atom η w := by
  have he : D.level 0 0 = θ := Acceleration.Start.width_zero ..
  simp [Record.reverse,Precision.Shuffle.coefficient,Precision.Shuffle.final,
    Precision.Shuffle.evaluate,Precision.Shuffle.sign,splitAt,Record.history,hx]
  rw [← congrArg (fun a => D.atom a w) he]
  exact D.lower_atom _ _

end Activation.Route.Trace

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
