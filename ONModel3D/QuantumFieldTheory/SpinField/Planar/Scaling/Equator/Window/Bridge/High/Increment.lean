module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Weigh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.High.Telescope
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! At each fixed power, the cost of revealing one coordinate is
quadratic in its amplitude. Gaussian tilting only changes the constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.High

open Window.Prediction StatisticalMechanics.FixedCenter.Five.Heat
open MeasureTheory hiding pdf

variable {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W W' : Ω → ι → ℝ}
    {X Y : Ω → ℝ} {A B : ℝ}

open Real

private theorem three (n : ℕ) {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (x+y+8*z)^n ≤ 10^n * (x^n+y^n+z^n) := by
  let m := max (max x y) z
  have hx' : x ≤ m := (le_max_left _ _).trans (le_max_left ..)
  have hy' : y ≤ m := (le_max_right _ _).trans (le_max_left ..)
  have hz' : z ≤ m := le_max_right ..
  have hm : m^n ≤ x^n+y^n+z^n := by
    have hma : max x y ^ n ≤ x^n+y^n := by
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
    (show x+y+8*z ≤ 10*m by linarith only [hx',hy',hz']) n).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

theorem mask_pow (n : ℕ) (y : ℝ) : (mask y ^ 4) ^ n = exp (4*n) * exp ((4*n) * |y|) := by
  rw [mask, ← pow_mul, ← exp_natCast_mul, ← exp_add]
  congr 1
  push_cast
  ring

variable {i : ι} {S : Ω → ℝ} {b K : ℝ}

private def chargeFn (n : ℕ) (μ : Measure Ω) (W : Ω → ι → ℝ) (X S : Ω → ℝ) (b A : ℝ)
    (z : ι → ℝ) :=
  (|mean μ W (fun ω => X ω * S ω) z| + A * |mean μ W S z| + 8*(b*A))^n

private theorem charge_ignore (n : ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Update W W' i S b) (X : Ω → ℝ) (A : ℝ) :
    Ignores i (chargeFn n μ W X S b A) := by
  intro y z hy
  unfold chargeFn
  rw [ignore_mean μ u.before u.old S y z hy, ignore_mean μ u.before u.old _ y z hy]

private theorem charge_bound {n : ℕ} (u : Update W W' i S b) (h : Test X A)
    (hb : 0 ≤ b) (hb' : b ≤ A) (hK : 1 ≤ K)
    (hs : moment μ W S n ≤ (K*A)^n)
    (hf : moment μ W (fun ω => X ω*S ω) n ≤ (K*A^2)^n) :
    (∫ z, chargeFn n μ W X S b A z ∂observed μ W 1) ≤
      10^n * (3 * (K*A^2)^n) := by
  have hA := hb.trans hb'
  have := probability_observed μ u.before 1
  have hf' := ((h.mul u.test).forecast μ u.before).abs.pow n
  have hs' := (((u.test.forecast μ u.before).abs.const_mul A).pow n)
  have hz := Test.const (ι → ℝ) ((b*A)^n)
  refine (integral_mono_of_nonneg (.of_forall fun z => by
    change 0 ≤ chargeFn n μ W X S b A z
    unfold chargeFn
    positivity)
    ((((hf'.add hs').add hz).const_mul (10^n)).integrable (observed μ W 1))
    (.of_forall fun _ => three n (abs_nonneg _) (mul_nonneg hA (abs_nonneg _))
      (mul_nonneg hb hA))).trans ?_
  rw [integral_const_mul,integral_add ((hf'.add hs').integrable _) (hz.integrable _),
    integral_add (hf'.integrable _) (hs'.integrable _),integral_const,probReal_univ,one_smul]
  simp only [mul_pow A, integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity : (0:ℝ) ≤ 10^n)
  have hm : b*A ≤ K*A^2 := (mul_le_mul_of_nonneg_right hb' hA).trans
    ((sq A).symm.le.trans (le_mul_of_one_le_left (sq_nonneg _) hK))
  have hc := pow_le_pow_left₀ (mul_nonneg hb hA) hm n
  have ht := mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ A^n)
  rw [← mul_pow,show A*(K*A) = K*A^2 by ring] at ht
  unfold moment at hf ht
  linarith only [hf,ht,hc]

def loss (n : ℕ) : ℝ := exp (4*n) * expCost (4*n) * (10^n * 3)

theorem loss_nonneg (n : ℕ) : 0 ≤ loss n := by
  unfold loss expCost
  positivity

theorem increment_le {n : ℕ} (u : Update W W' i S b) (h : Test X A)
    (hb : 0 ≤ b) (hb₁ : b ≤ 1) (hb' : b ≤ A) (hK : 1 ≤ K)
    (hs : moment μ W S n ≤ (K*A)^n)
    (hf : moment μ W (fun ω => X ω*S ω) n ≤ (K*A^2)^n) :
    delta n μ W W' X ≤ loss n * (b * (K*A^2))^n := by
  have hA := hb.trans hb'
  have hw (ω) : |W' ω i| ≤ 1 := by
    rw [u.new,abs_mul,abs_of_nonneg hb]
    exact (mul_le_of_le_one_right hb (u.test.bound ω)).trans hb₁
  have ht := ((((h.mul u.test).forecast μ u.before).abs.add
    ((u.test.forecast μ u.before).abs.const_mul A)).add
      (Test.const (ι → ℝ) (8*(b*A)))).pow n

  have hc : Ignores i (fun z => (b^n*exp (4*n)) * chargeFn n μ W X S b A z) :=
    fun y z he => congrArg ((b^n*exp (4*n)) * ·) (charge_ignore n μ u X A y z he)
  unfold delta
  refine (tilt μ u.after hw (F := fun z => (b^n*exp (4*n)) * chargeFn n μ W X S b A z)
    (ht.const_mul (b^n*exp (4*n)))
    (fun z => by unfold chargeFn; positivity) hc (4*n) (fun _ => by positivity) ?_).trans ?_
  · intro z
    refine (pow_le_pow_left₀ (abs_nonneg _) (u.point μ h hb hb₁ z) n).trans_eq ?_
    rw [mul_pow,mul_pow,mask_pow]
    unfold chargeFn
    rw [mul_assoc 8]
    ac_rfl
  rw [hc.observed_eq μ (ht.const_mul (b^n*exp (4*n))).meas u.before u.after u.same,
    integral_const_mul]
  have hn : 0 ≤ expCost (4*n) := by unfold expCost; positivity
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (charge_bound u h hb hb' hK hs hf) (by positivity : 0 ≤ b^n*exp (4*n)))
    hn).trans_eq ?_
  unfold loss
  rw [mul_pow b (K*A^2)]
  ring

def tariff (n : ℕ) : ℝ := tail n * (1+loss n)

theorem tariff_nonneg (n : ℕ) : 0 ≤ tariff n :=
  mul_nonneg (tail_nonneg n) (add_nonneg zero_le_one (loss_nonneg n))

theorem expense {n : ℕ} (hn : 0 < n) (he : Even n) (u : Update W W' i S b) (h : Test X A)
    (hb : 0 ≤ b) (hb₁ : b ≤ 1) (hb' : b ≤ A) (hK : 1 ≤ K)
    (hB : 0 < B) (hcost : b*A^2/B ≤ 1)
    (hx : moment μ W X n ≤ (K*B)^n)
    (hs : moment μ W S n ≤ (K*A)^n)
    (hf : moment μ W (fun ω => X ω*S ω) n ≤ (K*A^2)^n) :
    moment μ W' X n ≤ moment μ W X n + tariff n * (b*A^2/B)^2 * (K*B)^n := by
  rcases hb.eq_or_lt with hz|hp
  · have hw : W' = W := by
      funext ω j
      by_cases hc : j = i
      · subst j
        rw [u.new,u.old,← hz,zero_mul]
      exact u.same ω j hc
    simp [hw,← hz]
  have ha : 0 < b*A^2/B := by have := hp.trans_le hb'; positivity
  refine telescope hn he u h (Q := loss n) ha hcost hx ?_
  refine (increment_le u h hb hb₁ hb' hK hs hf).trans_eq ?_
  rw [mul_left_comm ((b*A^2/B)^n), ← mul_pow]
  rw [mul_comm K B, ← mul_assoc (b*A^2/B), div_mul_cancel₀ _ hB.ne']
  rw [show b*A^2*K = b*(K*A^2) by ring]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.High
end
