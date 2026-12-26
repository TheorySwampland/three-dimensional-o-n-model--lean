module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Diagonal.Observation
import Mathlib.Tactic

/-! A selected site contributes its strictly positive square to the
weighted physical coefficient. The additional pair on the other real
axis has size at most one after sign averaging. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Diagonal

open MeasureTheory Finset Moderate
open Moderate.Coupling (Distinct)
open Pivot (J u f)

variable {T : Type} [Fintype T] [AddCommGroup T] [DecidableEq T] {N : ℕ+}
  {β s h t : ℝ} {p : Site →+ T} {a b c d : Fin N} {S : Finset T} {w : T → ℝ}

open Stiffness.Predict (shell)
open Chance (selected)

theorem A_shell (β : ℝ) (p : Site →+ T) (hab : a ≠ b) (s h : ℝ) (c : Fin N)
    (S : Finset T) (w : T → ℝ) (i : S) (ξ : S → ℝ) :
    Weak.A S (Record.law (pendantAction β p a b s h)) Sum.inr b c w i ξ =
      ∑ k, Pivot.lift w k * shell (J β p) (u a h)
        (fun y => y (.inr i) b * y k b * f β p a b s h c S ξ y) 1 := by
  rw [A_eq β p hab]
  refine sum_congr rfl fun k _ => congrArg (_ * ·) ?_
  unfold Wick.mass
  exact congrArg (fun F => shell (J β p) (u a h) F 1) (funext fun y => by ring)

theorem Hstar_shell (β : ℝ) (p : Site →+ T) (hab : a ≠ b) (s h : ℝ) (c d : Fin N)
    (S : Finset T) (w : T → ℝ) (i j : S) (ξ : S → ℝ) :
    Weak.Hstar S (Record.law (pendantAction β p a b s h)) Sum.inr b c d w i j ξ =
      ∑ k, Pivot.lift w k * shell (J β p) (u a h)
        (fun y => y (.inr i) b * y k b * (y (.inr i) d * y (.inr j) d) *
          f β p a b s h c S ξ y) 1 := by
  rw [Hstar_eq β p hab]
  refine sum_congr rfl fun k _ => congrArg (_ * ·) ?_
  unfold Wick.mass
  exact congrArg (fun F => shell (J β p) (u a h) F 1) (funext fun y => by ring)

theorem A_pos (hβ : 0 ≤ β) (p : Site →+ T) (hd : Distinct a b c d)
    (s : ℝ) (hh : 0 ≤ h) (ht : 0 < t) (ω : T → Bool) (i : selected ω)
    (ξ : selected ω → ℝ) :
    0 < Weak.A (selected ω) (Record.law (pendantAction β p a b s h)) Sum.inr
      b c (Chance.source h t ω) i ξ := by
  have hf := (Pivot.f_smooth β p a b s h c _ ξ).continuous
  have hp := Pivot.f_pos β p a b s h c _ ξ
  rw [A_shell β p hd.ab]
  refine Finset.sum_pos' (fun k _ => mul_nonneg (lift_nonneg hh ht.le ω k) ?_)
    ⟨.inr i, mem_univ _, mul_pos (ht.trans_le (source_le hh t ω i)) ?_⟩
  · exact RealPair.pair_nonneg (Pivot.J_symm β p) (Pivot.J_nonneg hβ p)
      (Pivot.u_other hd.ab h) hf (fun y => (hp y).le) (Pivot.f_blind β p a s h hd.bc _ ξ)
      (.inr i) k 1
  simpa only [sq] using RealPair.square_pos (J β p) (u a h) hf hp b (.inr i)

theorem Hstar_le (hβ : 0 ≤ β) (p : Site →+ T) (hd : Distinct a b c d)
    (s : ℝ) (hh : 0 ≤ h) (ht : 0 < t) (ω : T → Bool) (i j : selected ω)
    (ξ : selected ω → ℝ) :
    Weak.Hstar (selected ω) (Record.law (pendantAction β p a b s h)) Sum.inr
      b c d (Chance.source h t ω) i j ξ ≤
    Weak.A (selected ω) (Record.law (pendantAction β p a b s h)) Sum.inr
      b c (Chance.source h t ω) i ξ := by
  rw [Hstar_shell β p hd.ab, A_shell β p hd.ab]
  refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (lift_nonneg hh ht.le ω k)
  exact RealPair.mixed_le (Pivot.J_symm β p) (Pivot.J_nonneg hβ p) (Pivot.u_other hd.ab h)
    hd.bd (Pivot.f_smooth β p a b s h c _ ξ).continuous
    (fun y => (Pivot.f_pos β p a b s h c _ ξ y).le) (Pivot.f_blind β p a s h hd.bc _ ξ)
    (.inr i) k (.inr i) (.inr j) (fun _ => zero_le_one) (fun _ => le_rfl)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Diagonal
end
