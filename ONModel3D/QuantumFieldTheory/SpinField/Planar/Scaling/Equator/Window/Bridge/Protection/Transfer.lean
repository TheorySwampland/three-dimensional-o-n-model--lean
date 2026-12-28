module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Increment
import Mathlib.Tactic.FieldSimp

/-! Transfer the comparison by finitely many increments. For any
total potential we choose enough increments that the product of
all quadratic errors is bounded by two. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection

open MeasureTheory NonGaussian
open NonGaussian.Bridge.Chain NonGaussian.Bridge.Chain.Marks
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] {v : I → ℝ}

private theorem divide (v : I → ℝ) (hv : 0 ≤ v) :
    ∃ (w : I → ℝ) (n : ℕ), 0 ≤ w ∧ (∀ i, v i = 0 → w i = 0) ∧
      n • w = v ∧ error w ^ n ≤ 2 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2 * amount v 1 ^ 2)
  have hn' : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) hn
  let w (i : I) := v i / n
  refine ⟨w,n,fun i => div_nonneg (hv i) hn'.le,fun i hi => by simp [w,hi],?_,?_⟩
  · funext i
    rw [Pi.smul_apply,nsmul_eq_mul]
    exact mul_div_cancel₀ _ hn'.ne'
  have h : amount w 1 = amount v 1 / n := by
    simp only [amount,Pi.one_apply,mul_one,Finset.sum_div,w]
  have he : (n:ℝ) * amount w 1 ^ 2 ≤ 1/2 := by
    rw [h]
    field_simp
    linarith only [hn]
  have h₂ : Real.exp (1/2) ≤ 2 := by
    have hl := Real.add_one_le_exp (-(1/2))
    rw [Real.exp_neg] at hl
    have ha := (le_inv_comm₀ (show 0 < -(1/2:ℝ) + 1 by norm_num) (Real.exp_pos _)).mp hl
    exact ha.trans_eq (by norm_num)
  rw [error,← ENNReal.ofReal_pow (Real.exp_pos _).le,← Real.exp_natCast_mul]
  simpa only [ENNReal.ofReal_ofNat] using
    ENNReal.ofReal_le_ofReal ((Real.exp_le_exp.mpr he).trans h₂)

variable [DecidableEq I] [Fintype E] {g : NonGaussian.Bridge.Graph I E}
    {B S : I → Prop} {W : Reading I} {k l : Kernel I} {c : ℝ≥0∞}

theorem Barrier.iteration (h : Barrier g B S W) (hv : 0 ≤ v)
    (hs : ∀ x, ¬ S x → v x = 0)
    (hkl : ∀ p, Clean B p → act k (Z g) p ≤ c * act l (Z g) p) (n : ℕ) :
    ∀ p, Clean B p → act k (tilt (n • v) W) p ≤ error v ^ n * c * act l (tilt (n • v) (Z g)) p := by
  induction n with
  | zero =>
    intro p hp
    have he (F : Reading I) : tilt 0 F = F := by
      funext q
      simp [tilt,amount]
    rw [zero_smul,he,he,pow_zero,one_mul]
    exact (Marks.below k hp.1 fun q hq hu => h.bound q hq (hu.trans hp.2.1)).trans (hkl p hp)
  | succ n ih =>
    intro p hp
    rw [succ_nsmul,pow_succ',mul_assoc (error v) (error v ^ n)]
    exact h.step (nsmul_nonneg hv n) hv hs ih hp

theorem Barrier.transfer (h : Barrier g B S W) (hv : 0 ≤ v)
    (hs : ∀ x, ¬ S x → v x = 0)
    (hkl : ∀ p, Clean B p → act k (Z g) p ≤ c * act l (Z g) p) :
    act k (tilt v (Z g)) 1 ≤ 4*c * act l (tilt v (Z g)) 1 := by
  obtain ⟨w,n,hw,hz,he,hc⟩ := divide v hv
  have hi := h.iteration hw (fun x hx => hz x (hs x hx)) hkl n 1
    ⟨zero_le_one,le_rfl,fun _ _ => rfl⟩
  rw [he] at hi
  have hu : act k (tilt v (Z g)) 1 ≤ 2 * act k (tilt v W) 1 := by
    rw [← act_scale k (measurable_tilt v h.measurable)]
    refine Marks.below k zero_le_one fun p hp hu => ?_
    rw [tilt,tilt,mul_left_comm 2]
    exact mul_le_mul_right (h.large p hp hu) _
  refine (hu.trans (mul_le_mul_right hi _)).trans ?_
  rw [← mul_assoc,← mul_assoc]
  refine mul_le_mul_left (mul_le_mul_left ?_ _) _
  exact (mul_le_mul_right hc 2).trans_eq (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection
