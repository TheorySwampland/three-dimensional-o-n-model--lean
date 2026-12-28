module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Weigh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Telescope
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A single reading pays its squared amplitude times the fourth power of the smaller scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction

open StatisticalMechanics.FixedCenter.Five.Heat
open MeasureTheory hiding pdf

variable {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W W' : Ω → ι → ℝ}
    {X Y : Ω → ℝ} {A B : ℝ}

open Real

private theorem three {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (x+y+8*z)^16 ≤ 10^16 * (x^16+y^16+z^16) := by
  let m := max (max x y) z
  have hx' : x ≤ m := (le_max_left _ _).trans (le_max_left ..)
  have hy' : y ≤ m := (le_max_right _ _).trans (le_max_left ..)
  have hz' : z ≤ m := le_max_right ..
  have hm : m^16 ≤ x^16+y^16+z^16 := by
    have hma : max x y ^ 16 ≤ x^16+y^16 := by
      rcases le_total x y with h|h
      · rw [max_eq_right h]
        exact le_add_of_nonneg_left (by positivity)
      · rw [max_eq_left h]
        exact le_add_of_nonneg_right (by positivity)
    unfold m
    rcases le_total (max x y) z with h|h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left h]
      exact hma.trans (le_add_of_nonneg_right (by positivity))
  refine (pow_le_pow_left₀ (by positivity)
    (show x+y+8*z ≤ 10*m by linarith only [hx',hy',hz']) 16).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

theorem mask_pow (y : ℝ) : (mask y ^ 4) ^ 16 = exp 64 * exp (64 * |y|) := by
  rw [mask, ← pow_mul, ← exp_natCast_mul, ← exp_add]
  congr 1
  push_cast
  ring

variable {i : ι} {S : Ω → ℝ} {b K : ℝ}

private def chargeFn (μ : Measure Ω) (W : Ω → ι → ℝ) (X S : Ω → ℝ) (b A : ℝ)
    (z : ι → ℝ) :=
  (|mean μ W (fun ω => X ω * S ω) z| + A * |mean μ W S z| + 8*(b*A))^16

private theorem charge_ignore (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Update W W' i S b) (X : Ω → ℝ) (A : ℝ) :
    Ignores i (chargeFn μ W X S b A) := by
  intro y z hy
  unfold chargeFn
  rw [ignore_mean μ u.before u.old S y z hy, ignore_mean μ u.before u.old _ y z hy]

private theorem charge_bound (u : Update W W' i S b) (h : Test X A)
    (hb : 0 ≤ b) (hb' : b ≤ A) (hK : 1 ≤ K)
    (hs : moment μ W S 16 ≤ (K*A)^16)
    (hf : moment μ W (fun ω => X ω*S ω) 16 ≤ (K*A^2)^16) :
    (∫ z, chargeFn μ W X S b A z ∂observed μ W 1) ≤
      10^16 * (3 * (K*A^2)^16) := by
  have hA := hb.trans hb'
  have := probability_observed μ u.before 1
  have hf' := ((h.mul u.test).forecast μ u.before).abs.pow 16
  have hs' := (((u.test.forecast μ u.before).abs.const_mul A).pow 16)
  have hz := Test.const (ι → ℝ) ((b*A)^16)
  refine (integral_mono_of_nonneg (.of_forall fun z => by
    change 0 ≤ chargeFn μ W X S b A z
    unfold chargeFn
    positivity)
    ((((hf'.add hs').add hz).const_mul (10^16)).integrable (observed μ W 1))
    (.of_forall fun _ => three (abs_nonneg _) (mul_nonneg hA (abs_nonneg _))
      (mul_nonneg hb hA))).trans ?_
  rw [integral_const_mul,integral_add ((hf'.add hs').integrable _) (hz.integrable _),
    integral_add (hf'.integrable _) (hs'.integrable _),integral_const,probReal_univ,one_smul]
  simp only [mul_pow A, integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 10^16)
  have hm : b*A ≤ K*A^2 := (mul_le_mul_of_nonneg_right hb' hA).trans
    ((sq A).symm.le.trans (le_mul_of_one_le_left (sq_nonneg _) hK))
  have hc := pow_le_pow_left₀ (mul_nonneg hb hA) hm 16
  have ht := mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ A^16)
  unfold moment at hf ht
  linarith only [hf,ht,hc]

def loss : ℝ := exp 64 * expCost 64 * (10^16 * 3)

theorem loss_nonneg : 0 ≤ loss := by
  unfold loss expCost
  positivity

theorem Update.increment_le (u : Update W W' i S b) (h : Test X A)
    (hb : 0 ≤ b) (hb₁ : b ≤ 1) (hb' : b ≤ A) (hK : 1 ≤ K)
    (hs : moment μ W S 16 ≤ (K*A)^16)
    (hf : moment μ W (fun ω => X ω*S ω) 16 ≤ (K*A^2)^16) :
    increment μ W W' X ≤ loss * (b * (K*A^2))^16 := by
  have hA := hb.trans hb'
  have hw (ω) : |W' ω i| ≤ 1 := by
    rw [u.new,abs_mul,abs_of_nonneg hb]
    exact (mul_le_of_le_one_right hb (u.test.bound ω)).trans hb₁
  have ht := ((((h.mul u.test).forecast μ u.before).abs.add
    ((u.test.forecast μ u.before).abs.const_mul A)).add
      (Test.const (ι → ℝ) (8*(b*A)))).pow 16

  have hc : Ignores i (fun z => (b^16*exp 64) * chargeFn μ W X S b A z) :=
    fun y z he => congrArg ((b^16*exp 64) * ·) (charge_ignore μ u X A y z he)
  unfold increment
  refine (tilt μ u.after hw (F := fun z => (b^16*exp 64) * chargeFn μ W X S b A z)
    (ht.const_mul (b^16*exp 64))
    (fun z => by unfold chargeFn; positivity) hc 64 (fun _ => by positivity) ?_).trans ?_
  · intro z
    refine (pow_le_pow_left₀ (abs_nonneg _) (u.point μ h hb hb₁ z) 16).trans_eq ?_
    rw [mul_pow,mul_pow,mask_pow]
    unfold chargeFn
    rw [mul_assoc 8]
    ac_rfl
  rw [hc.observed_eq μ (ht.const_mul (b^16*exp 64)).meas u.before u.after u.same,
    integral_const_mul]
  have hn : 0 ≤ expCost 64 := by unfold expCost; positivity
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (charge_bound u h hb hb' hK hs hf) (by positivity : 0 ≤ b^16*exp 64))
    hn).trans_eq ?_
  unfold loss
  ring

def price : ℝ := tailMass * (1+loss)

theorem price_nonneg : 0 ≤ price :=
  mul_nonneg tailMass_nonneg (add_nonneg zero_le_one loss_nonneg)

theorem Update.expense (u : Update W W' i S b) (h : Test X A)
    (hb : 0 ≤ b) (hb₁ : b ≤ 1) (hb' : b ≤ A) (hK : 1 ≤ K)
    (hB : 0 < B) (hcost : b*A^2/B ≤ 1)
    (hx : moment μ W X 16 ≤ (K*B)^16)
    (hs : moment μ W S 16 ≤ (K*A)^16)
    (hf : moment μ W (fun ω => X ω*S ω) 16 ≤ (K*A^2)^16) :
    moment μ W' X 16 ≤ moment μ W X 16 + price * (b*A^2/B)^2 * (K*B)^16 := by
  rcases hb.eq_or_lt with hz|hp
  · have hw : W' = W := by
      funext ω j
      by_cases hc : j = i
      · subst j
        rw [u.new,u.old,← hz,zero_mul]
      exact u.same ω j hc
    simp [hw,← hz]
  have ha : 0 < b*A^2/B := by have := hp.trans_le hb'; positivity
  refine u.telescope h (Q := loss) ha hcost hx ?_
  refine (u.increment_le h hb hb₁ hb' hK hs hf).trans_eq ?_
  rw [mul_left_comm ((b*A^2/B)^16), ← mul_pow]
  rw [mul_comm K B, ← mul_assoc (b*A^2/B), div_mul_cancel₀ _ hB.ne']
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction
end
