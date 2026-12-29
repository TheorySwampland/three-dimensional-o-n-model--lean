module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Energy.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Energy.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Energy.Sum
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Energy.Reading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transfer the whole truncated family of potential layers to the
reference law. The shift of each local window is exact. Only the
change from its own window to the large box contributes an error. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset Filter MeasureTheory NonGaussian Reference
open Meet.Reading (project positive record)
open Meet.Taylor (table)
open Real (log exp)
open Interior (sharp)
open Recovery.Letter (Word)
open scoped Classical Topology ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {k m n a J : ℕ} {d D δ κ : ℝ}
    {f g : ∀ r, Word A r → ℝ}

open StatisticalMechanics.PhaseDiagram.Pressure (box_card)

theorem Decays.column (hd : 0 < d) (hf : Decays p k d D f) (r : ℕ) :
    layer_size p k f r ≤ D := by
  have hr : 1 ≤ exp (d*(r:ℝ)) := Real.one_le_exp (by positivity)
  exact (le_mul_of_one_le_left lpNorm_nonneg hr).trans
    ((hf.summable.le_tsum r (fun i _ => mul_nonneg (Real.exp_nonneg _) lpNorm_nonneg)).trans
      hf.bound)

private theorem count (n : ℕ) :
    (Fintype.card ↥(range (n/16+1)):ℝ) * Fintype.card ↥(box (3*n/4)) ≤
      8 * (1+(n:ℝ))^4 := by
  rw [Fintype.card_coe,card_range,Fintype.card_coe,box_card]
  push_cast
  have h₁ : ((n/16:ℕ):ℝ) ≤ n := by exact_mod_cast (Nat.div_le_self n 16)
  have h₂ : ((3*n/4:ℕ):ℝ) ≤ n := by exact_mod_cast (show 3*n/4 ≤ n by omega)
  have h₃ : 2*((3*n/4:ℕ):ℝ)+1 ≤ 2*(1+(n:ℝ)) := by linarith only [h₂]
  refine (mul_le_mul
    (show ((n/16:ℕ):ℝ)+1 ≤ 1+n by linarith only [h₁])
    (pow_le_pow_left₀ (by positivity) h₃ 3) (by positivity) (by positivity)).trans_eq ?_
  ring

theorem energy_change (hP : Homogeneous p) (hQ : Homogeneous q)
    (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S x, 0 < entries q S x)
    (hd : 0 < d) (hf : Decays p (2*k) d D f) (hk : 0 < k) (hJ : 0 < J)
    (hδ : distance (2*J) a p q ≤ δ) (n : ℕ) :
    (table q hq (box n)).mean (fun y =>
      |sharp p q (box n) (energy f n) y - energy (sharpen p q f) n y|^k) ≤
      (8 * (1+(n:ℝ))^4)^k * ((4*3^J)*D^k*((1+(n:ℝ))^a*δ)^J) := by
  let F (l : ∀ r, Word A r → ℝ) (r : ↥(range (n/16+1))) (u : ↥(box (3*n/4))) (x : Word A n) :=
    l r.val (energy_word (energy_support (Nat.lt_succ_iff.mp (mem_range.mp r.property))
      u.property) x)
  have hδ' := (distance_nonneg (2*J) a p q).trans hδ
  have hD : 0 ≤ D := lpNorm_nonneg.trans (hf.column hd 0)
  let C := (4*3^J)*D^k*((1+(n:ℝ))^a*δ)^J
  have hC : 0 ≤ C := by unfold C; positivity
  refine le_trans (sharp_sum_prod (p := p) hq hk (F f) (F (sharpen p q f)) ?_)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (count n) _) hC)
  intro r u
  have he := energy_sharp_change hP hQ hp hq (Nat.lt_succ_iff.mp (mem_range.mp r.property))
    u.property hJ hδ hk f
  refine he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity))
  rw [word_moment hp _ _ (show 0 < 2*k by omega)]
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  rw [← pow_mul,Nat.mul_comm k 2]
  exact pow_le_pow_left₀ lpNorm_nonneg (hf.column hd r.val) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
