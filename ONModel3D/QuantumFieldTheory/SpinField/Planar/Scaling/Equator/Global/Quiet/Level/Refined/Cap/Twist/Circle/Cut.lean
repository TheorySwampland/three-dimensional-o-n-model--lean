module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Circle.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Circle.Spacing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The entry circle and the two angular cuts fit a single
uniform family, including at the seam and the half-turn. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Circle

open Real Set Metric
open Twist.Fan (Strip Step Panel point angle)
open Refined.Piece (Edge edge)
open Refined.Clearance (Family)
open scoped ComplexConjugate

variable {u p q s w a t b r R : ℝ} {z y : ℂ} {k n j : ℕ}
    {K : Finset (ℂ × ℝ)}

def turns (a w : ℝ) : Finset (ℂ × ℝ) :=
  {(direction a,√2),(direction (a+w),√2),(Complex.I,√2)}

theorem turns_radius (h : (z,r) ∈ turns a w) : r = √2 := by
  simp only [turns,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at h
  exact h.elim And.right fun h => h.elim And.right And.right

theorem angular (hk : 0 < k) (hj : j < count k n)
    (hw : Fan.width k n ≤ 1) (hs : s^4 ≤ Fan.width k n/4) :
    Family (turns (angle k n j) (Fan.width k n)) s 20 3 := by
  have hl : (1:ℝ) ≤ √2 := Real.one_lt_sqrt_two.le
  have hu : √(2:ℝ) ≤ 20 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have ht : s^4 ≤ √(2:ℝ) := by linarith only [hl,hs,hw]
  have hi := single (i := (Complex.I,√(2:ℝ))) ht hu
  have h₁ (i : ℕ) (hi : i ≤ count k n)
      (hn : (Complex.I,√(2:ℝ)) ≠ (direction (angle k n i),√(2:ℝ))) :
      s^4 ≤ dist (direction (angle k n i),√(2:ℝ)) (Complex.I,√(2:ℝ)) := by
    rcases middle hk hi with he|he
    · exact (hn (by rw [he])).elim
    exact centers (hs.trans he)
  unfold turns
  rw [← Fan.next]
  refine Packet.extend (Packet.extend hi ht hu ?_) ht hu ?_
  · intro i hi' hn
    rcases Finset.mem_singleton.mp hi' with rfl
    exact h₁ _ (Nat.succ_le_of_lt hj) hn
  intro i hi' hn
  rcases Finset.mem_insert.mp hi' with rfl|hi'
  · apply centers
    rw [directions,Fan.next]
    have h₀ : |angle k n j - (angle k n j + Fan.width k n)| = Fan.width k n := by
      rw [sub_add_cancel_left,abs_neg,abs_of_pos (Fan.positive hk n)]
    refine le_trans ?_ (lower (h₀.trans_le (hw.trans (by linarith only [Real.pi_gt_three]))))
    rw [h₀]
    linarith only [hs,Fan.positive hk n]
  rcases Finset.mem_singleton.mp hi' with rfl
  exact h₁ _ hj.le hn

theorem sweep (h : (Complex.I,√(2:ℝ)) ∈ K) (ha : (direction a,√(2:ℝ)) ∈ K) :
    Edge K (Fan.sweep a) := by
  unfold Fan.sweep
  split
  · simp [Edge]
  split
  · simp [Edge]
  split
  · exact (edge h).inter (edge ha)
  exact (edge h).union (edge ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Circle
end
