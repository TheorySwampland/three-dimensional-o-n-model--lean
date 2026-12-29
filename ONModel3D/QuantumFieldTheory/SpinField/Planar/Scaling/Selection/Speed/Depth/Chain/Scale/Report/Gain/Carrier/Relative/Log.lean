module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Energy.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor.Panel
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The discarded large-word logarithm and the five contributions to
the relative energy are assessed in the same word measure. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Relative

open Finset Filter MeasureTheory NonGaussian Reference
open Meet.Reading (project positive record)
open Meet.Taylor (table loss direction)
open Real (log exp)
open Interior (sharp)
open Recovery.Letter (Word)
open scoped Classical Topology ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {k m n a J : ℕ} {d D δ κ : ℝ}
    {f g : ∀ r, Word A r → ℝ}

open UniqueCFT.Report (Law)

private theorem five_pow (x y z u v : ℝ) (hk : 0 < k) :
    |x + (y + (z + (u - v)))|^k ≤
      5^(k-1) * (|x|^k + (|y|^k + (|z|^k + (|u|^k + |v|^k)))) := by
  let a : Fin 5 → ℝ := ![x,y,z,u,-v]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have h := (pow_le_pow_left₀ (abs_nonneg _) (abs_sum_le_sum_abs a univ) (k+1)).trans
    (pow_sum_le_card_mul_sum_pow (fun i _ => abs_nonneg (a i)) k)
  simpa [a,Fin.sum_univ_succ,sub_eq_add_neg] using h

theorem five {Ω : Type} [Fintype Ω] (P : Law Ω) (hk : 0 < k)
    (F x y z u v : Ω → ℝ) (h : ∀ i, F i = x i + (y i + (z i + (u i - v i)))) :
    P.mean (fun i => |F i|^k) ≤
      5^(k-1) * (P.mean (fun i => |x i|^k) + (P.mean (fun i => |y i|^k) +
        (P.mean (fun i => |z i|^k) + (P.mean (fun i => |u i|^k) + P.mean (fun i => |v i|^k))))) := by
  rw [← P.mean_add,← P.mean_add,← P.mean_add,← P.mean_add,← P.mean_const_mul]
  exact P.mean_mono fun i => by rw [h]; exact five_pow _ _ _ _ _ hk

theorem missing_log (hκ : 0 < κ) (hp : Lower p κ) (hq : ∀ V x, 0 < entries q V x)
    (hk : 0 < k) (hJ : 0 < J) (hδ : distance (2*J) a p q ≤ δ) (n : ℕ) :
    let F := fun x => log (entries p (box n) x)
    (table q hq (box n)).mean (fun x => |F x - sharp p q (box n) F x|^k) ≤
      loss κ (box n)^k * (2*3^(2*J)*((1+(n:ℝ))^a*δ)^(2*J)) := by
  intro F
  let Q := table q hq (box n)
  have hpoint (x : Word A n) :
      |F x - sharp p q (box n) F x|^k ≤
        loss κ (box n)^k * Interior.discarded p q (box n) x := by
    by_cases hg : Interior.good p q (box n) x
    · simp only [sharp,Interior.discarded,ite_eq_left hg,sub_self,abs_zero,zero_pow hk.ne',mul_zero]
      exact le_rfl
    simp only [sharp,Interior.discarded,ite_eq_right hg,sub_zero,mul_one]
    obtain ⟨hl,hu⟩ := Meet.Taylor.floor_log hκ hp (box n) x
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
    unfold F loss
    rw [abs_of_nonpos hu]
    linarith only [hl]
  refine (Q.mean_mono hpoint).trans ?_
  rw [Q.mean_const_mul]
  refine mul_le_mul_of_nonneg_left ((Interior.discarded_moment (p := p) hq (box n) (2*J)).trans ?_)
    (pow_nonneg (Meet.Taylor.loss_nonneg ..) _)
  have hR : 0 ≤ (1+(n:ℝ))^a := by positivity
  have hz := distance_nonneg (2*J) a p q
  exact mul_le_mul_of_nonneg_left ((moment_le (by omega : 0 < 2*J) a p q n).trans
    (pow_le_pow_left₀ (mul_nonneg hR hz) (mul_le_mul_of_nonneg_left hδ hR) _)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Relative
