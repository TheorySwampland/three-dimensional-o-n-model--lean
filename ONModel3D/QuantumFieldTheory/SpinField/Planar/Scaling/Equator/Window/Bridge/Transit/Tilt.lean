module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit.Protect
import Mathlib.Tactic.Ring

/-! The penalty is an exterior exponential reading multiplied by
a scalar independent of the chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit

open MeasureTheory Finset
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge NonGaussian.Bridge.Chain
open NonGaussian.Relative (clock)
open Record.Contact (around)
open scoped ENNReal

variable {Λ : Finset Site}
local notation "G" => freeGraph betaChi_pos.le Λ

def tilt (v : ↥Λ → ℝ) : Reading ↥Λ :=
  fun r => ENNReal.ofReal (Real.exp (-(∑ x, v x * (1-r x))))

theorem measurable_tilt (v : ↥Λ → ℝ) : Measurable (tilt v) :=
  (measurable_fun_sum _ fun x _ => (measurable_const.mul
    (measurable_const.sub (measurable_pi_apply x)))).neg.exp.ennreal_ofReal

def fee (S : Finset Site) (t : ℝ) (x : ↥Λ) : ℝ :=
  if x.val ∈ S then t else 0

theorem tilt_fee {S : Finset Site} (f : Site → ↥Λ) (hf : ∀ x ∈ S, (f x).val = x)
    (t : ℝ) (h : History ↥Λ) (hn : 0 ≤ h 0) (hu : h 0 ≤ 1) :
    tilt (fee S t) (h 0) = ENNReal.ofReal (weight (clock f) S t h) := by
  unfold tilt weight NonGaussian.Relative.Clock.spent
  congr 3
  simp only [fee,ite_mul,zero_mul,← sum_filter,mul_sum]
  refine sum_bij (fun i _ => i.val) (fun i hi => (mem_filter.mp hi).2)
    (fun i _ j _ hij => Subtype.ext hij) ?_ ?_
  · exact fun x hx => ⟨f x,mem_filter.mpr ⟨mem_univ _,(hf x hx).symm ▸ hx⟩,hf x hx⟩
  intro x hx
  have he : f x.val = x := Subtype.ext (hf x.val (mem_filter.mp hx).2)
  change t * (1 - h 0 x) = t * Occupation.time (f x.val) h
  rw [he,Occupation.time_eq hn hu]

theorem Projection.tilted {L : ℕ} (p : Projection L) (i : ℕ) (z : Site)
    (v : ↥Λ → ℝ) (hn : 0 ≤ v) (hv : ∀ x : ↥Λ, x.val ∈ around z (L*2^i) → v x = 0)
    (k l : Kernel ↥Λ) (c : ℝ≥0∞)
    (hc : ∀ q : ↥Λ → ℝ, 0 ≤ q → q ≤ 1 →
      (∀ x : ↥Λ, x.val ∈ around z (10*2^i) → q x = 1) →
      act k (Z G) q ≤ c * act l (Z G) q) :
    act k (Z G * tilt v) 1 ≤ 4*c * act l (Z G * tilt v) 1 := by
  let u := ENNReal.ofReal (Real.exp (-(∑ x, v x)))
  let H : Reading ↥Λ := fun r => ENNReal.ofReal (Real.exp (∑ x, v x*r x)) * Z G r
  have hm : Measurable H :=
    (measurable_fun_sum _ fun x _ => measurable_const.mul (measurable_pi_apply x)).exp.ennreal_ofReal.mul
      (measurable_Z _)
  have he : Z G * tilt v = fun r => u * H r := by
    funext r
    simp only [Pi.mul_apply,tilt,u,H,mul_sub,mul_one,sum_sub_distrib,neg_sub,
      ← mul_assoc,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
    rw [mul_comm,sub_eq_add_neg,add_comm]
  rw [he,act_scale _ hm,act_scale _ hm,mul_left_comm (4*c)]
  exact mul_le_mul_right (p i Λ z v hn hv k l c hc) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit
end
