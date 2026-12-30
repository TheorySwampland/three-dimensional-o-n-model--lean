module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Transfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Conditional entropy estimates from two unconditional likelihood bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report
open Meet.Prefix (collect values attained)
open scoped Classical

variable {X I J : Type} [Fintype X] {p q : Law X} {u : X → I} {v : X → J}
    {f g : X → ℝ} {k : ℕ} {M : ℝ}


open Meet.Taylor (logChange)

variable {B d : ℝ}

def charge (B d : ℝ) := (48 + 144*B^2)*d^2

theorem charge_nonneg (B d : ℝ) : 0 ≤ charge B d := by
  unfold charge
  positivity

private theorem score_square (p q : Law X) (u : X → I) (x : X) (h : 0 ≤ score p q u x) :
    score p q u x ^ 2 ≤ expect p u (fun y => logChange p q y ^ 2) x := by
  have e := expect_power p u (logChange p q) (by decide : 0 < 2) x
  simp only [sq_abs] at e
  exact (pow_le_pow_left₀ h (score_le p q u x) 2).trans e

private theorem score_price (p q : Law X) (u : X → I) (x : X) :
    score p q u x ^ 2 ≤ expect p u (fun y => logChange p q y ^ 2) x +
      expect q u (fun y => logChange p q y ^ 2) x := by
  have h (r : Law X) : 0 ≤ expect r u (fun y => logChange p q y ^ 2) x :=
    (slice r u x).mean_nonneg fun _ => sq_nonneg _
  rcases le_total 0 (score p q u x) with he | he
  · exact (score_square p q u x he).trans (le_add_of_nonneg_right (h q))
  have hh : 0 ≤ score q p u x := by rw [score_swap]; exact neg_nonneg.mpr he
  have hm := score_square q p u x hh
  simp only [log_swap p q,score_swap p q,neg_sq] at hm
  exact hm.trans (le_add_of_nonneg_left (h p))

private theorem innovation_square (r p q : Law X) (u : X → I) (x : X) :
    expect r u (fun y => innovation p q u y ^ 2) x ≤
      2 * (expect r u (fun y => logChange p q y ^ 2) x + score p q u x ^ 2) := by
  let S := score p q u x
  have h := (slice r u x).mean_mono (f := fun y => innovation p q u y.val ^ 2)
    (g := fun y => 2 * (logChange p q y.val ^ 2 + S^2)) fun y => by
      rw [innovation,sees_score p q u (mem_filter.mp y.property).2]
      dsimp only [S]
      linarith only [sq_nonneg (logChange p q y.val + score p q u x)]
  rw [Law.mean_const_mul,Law.mean_add _ _ (fun _ => S^2),Law.mean_const] at h
  exact h

theorem entropy_price (p q : Law X) (u : X → I) (x : X) :
    expect p u (innovation p q u) x ≤
      6 * (expect p u (fun y => logChange p q y ^ 2) x +
        expect q u (fun y => logChange p q y ^ 2) x) := by
  refine (innovation_upper p q u x).trans ?_
  linarith only [innovation_square p p q u x,innovation_square q p q u x,score_price p q u x]

/-- The hypotheses involve only the laws before observing the record. -/
structure Close (p q : Law X) (k : ℕ) (B d : ℝ) : Prop where
  nonneg : 0 ≤ B
  uniform : ∀ x, |logChange p q x| ≤ B
  left : Moment p (2*k) d (logChange p q)
  right : Moment q (2*k) d (logChange p q)

theorem Close.swap (h : Close p q k B d) : Close q p k B d where
  nonneg := h.nonneg
  uniform x := by rw [log_swap p q,abs_neg]; exact h.uniform x
  left := h.right.flip
  right := h.left.flip

theorem Close.entropy (h : Close p q k B d) (hk : 0 < k) (u : X → I) :
    Moment p k (charge B d) (expect p u (innovation p q u)) := by
  have hb (x : X) : |expect q u (fun y => logChange p q y ^ 2) x| ≤ B^2 := by
    refine expect_bound q u ?_ x
    intro y
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (h.uniform y) 2
  have hc := (h.right.sq.post hk u).cross hb (sq_nonneg B) h.left.flip hk
  have hm := ((h.left.sq.post hk u).add hc hk).mul (g := fun _ => 6) (by norm_num : (0:ℝ) ≤ 6)
    (fun _ => by norm_num)
  refine (hm.mono ?_).dom fun x => ?_
  · unfold charge
    exact le_of_eq (by ring)
  · rw [abs_of_nonneg (innovation_nonneg p q u x)]
    exact (entropy_price p q u x).trans (le_abs_self _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
