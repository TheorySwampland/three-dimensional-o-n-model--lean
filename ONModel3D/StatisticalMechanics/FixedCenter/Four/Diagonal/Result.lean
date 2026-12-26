module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Diagonal.Physical
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Diagonal.Slot
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Pivot.Result
import Mathlib.Tactic

/-! Lower diagonal comparison for the two-path coefficient with a
Gaussian reading at the marked pendant, center/weaker.md, (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Diagonal

open MeasureTheory Finset Moderate
open Moderate.Coupling (Distinct)
open Pivot (J u f)

variable {T : Type} [Fintype T] [AddCommGroup T] [DecidableEq T] {N : ℕ+}
  {β s h t : ℝ} {p : Site →+ T} {a b c d : Fin N} {S : Finset T} {w : T → ℝ}

open Chance (selected)
open Stiffness.Predict (shell)

private theorem single_bound (hβ : 0 ≤ β) (p : Site →+ T) (hd : Distinct a b c d)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hh : 0 ≤ h) (hh' : h ≤ 1)
    (i : S) (ξ : S → ℝ) (k : Vertex T) :
    constant N * Real.exp (-4 * |ξ i|) * shell (J β p) (u a h)
        (fun y => y (.inr i) b * y k b * f β p a b s h c S ξ y) 1 ≤
      shell (J β p) (u a h)
        (fun y => y (.inr i) b * y k b * (y (.inr i) d * y (.inr i) d) *
          f β p a b s h c S ξ y) 1 := by
  let z := Noise.project (erase_subset i.val S) ξ
  have hi : i.val ∉ S.erase i.val := Finset.notMem_erase _ _
  have he : constant N * Real.exp (-4 * |ξ i|) =
      RealPair.constant N * Real.exp (-1 - 4 * |ξ i|) := by
    rw [constant, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [he, Pivot.f_eq_erase β p a b s h c i.property ξ]
  simpa only [sq] using
    RealPair.record_diagonal (Pivot.J_symm β p) (Pivot.J_nonneg hβ p) (Pivot.u_other hd.ab h)
      hd.bd hd.bc (Pivot.f_smooth β p a b s h c _ z).continuous
      (fun y => (Pivot.f_pos β p a b s h c _ z y).le) (Pivot.f_blind β p a s h hd.bc _ z)
      (.inr i) k (.inl i) Sum.inr_ne_inl (Pivot.J_pendant β p i)
      (Pivot.u_norm a hh hh' (.inr i)) (Pivot.f_compare β p hd.ab hs hs' h c z hi) (ξ i)

theorem Hstar_diagonal (hβ : 0 ≤ β) (p : Site →+ T) (hd : Distinct a b c d)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hh : 0 ≤ h) (hh' : h ≤ 1) (ht : 0 < t)
    (ω : T → Bool) (i : selected ω) (ξ : selected ω → ℝ) :
    constant N * Real.exp (-4 * |ξ i|) *
      Weak.A (selected ω) (Record.law (pendantAction β p a b s h)) Sum.inr
        b c (Chance.source h t ω) i ξ ≤
    Weak.Hstar (selected ω) (Record.law (pendantAction β p a b s h)) Sum.inr
      b c d (Chance.source h t ω) i i ξ := by
  rw [A_shell β p hd.ab, Hstar_shell β p hd.ab, Finset.mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [mul_left_comm (_ * Real.exp _)]
  exact mul_le_mul_of_nonneg_left (single_bound hβ p hd hs hs' hh hh' i ξ k)
    (lift_nonneg hh ht.le ω k)

theorem q_diagonal (hβ : 0 ≤ β) (p : Site →+ T) (hd : Distinct a b c d)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hh : 0 ≤ h) (hh' : h ≤ 1) (ht : 0 < t)
    (ω : T → Bool) (i : selected ω) (ξ : selected ω → ℝ) :
    constant N * Real.exp (-4 * |ξ i|) * t *
      Weak.A (selected ω) (Record.law (pendantAction β p a b s h)) Sum.inr
        b c (Chance.source h t ω) i ξ ≤
    Form.q β p a b s h c (selected ω) (Chance.source h t ω) i i ξ := by
  rw [mul_comm (_ * Real.exp _) t, mul_assoc t]
  exact (mul_le_mul_of_nonneg_left (Hstar_diagonal hβ p hd hs hs' hh hh' ht ω i ξ) ht.le).trans
    (t_Hstar_le hβ p hd hs hh ht ω i i ξ)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Diagonal
end
