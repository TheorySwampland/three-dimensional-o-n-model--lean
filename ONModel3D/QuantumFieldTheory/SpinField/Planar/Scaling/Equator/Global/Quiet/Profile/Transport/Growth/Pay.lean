module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Mesh.Total
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Track exponential rates for the explicit Ward costs. A negative
margin absorbs every fixed prefactor after passing to a deeper visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward.Growth

open Filter Real Set
open scoped Topology

variable {M T f g : ℕ → ℝ} {x y z K p q r : ℝ}

def Pay (M : ℕ → ℝ) (x : ℝ) (f : ℕ → ℝ) : Prop :=
  ∃ C > (0:ℝ), ∀ᶠ i in atTop, |f i| ≤ C*exp (x*M i)

theorem fixed (M : ℕ → ℝ) (K : ℝ) : Pay M 0 (fun _ => K) :=
  ⟨|K|+1,by positivity,.of_forall fun _ => by simp⟩

theorem Pay.change (hf : Pay M x f) (he : ∀ᶠ i in atTop, g i = f i) :
    Pay M x g := by
  obtain ⟨C,hC,h⟩ := hf
  exact ⟨C,hC,(he.and h).mono fun i hi => by rw [hi.1]; exact hi.2⟩

theorem Pay.weaken (hf : Pay M x f) (hM : Tendsto M atTop atTop) (he : x ≤ y) :
    Pay M y f := by
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨C,hC,?_⟩
  filter_upwards [h,hM.eventually_ge_atTop 0] with i hi hp
  exact hi.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right he hp)) hC.le)

theorem Pay.add (hf : Pay M x f) (hg : Pay M x g) :
    Pay M x (fun i => f i + g i) := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨D,hD,k⟩ := hg
  exact ⟨C+D,by positivity,(h.and k).mono fun i hi =>
    (abs_add_le ..).trans ((add_le_add hi.1 hi.2).trans_eq (add_mul ..).symm)⟩

theorem Pay.mul (hf : Pay M x f) (hg : Pay M y g) :
    Pay M (x+y) (fun i => f i*g i) := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨D,hD,k⟩ := hg
  refine ⟨C*D,by positivity,?_⟩
  filter_upwards [h,k] with i hi hj
  rw [abs_mul,add_mul,exp_add]
  exact (mul_le_mul hi hj (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem Pay.left (hf : Pay M x f) (K : ℝ) : Pay M x (fun i => K*f i) := by
  simpa only [zero_add] using (fixed M K).mul hf

theorem Pay.right (hf : Pay M x f) (K : ℝ) : Pay M x (fun i => f i*K) := by
  simpa only [add_zero] using hf.mul (fixed M K)

theorem Pay.pow (hf : Pay M x f) (n : ℕ) : Pay M (n*x) (fun i => f i ^ n) := by
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨C^n,by positivity,?_⟩
  filter_upwards [h] with i hi
  rw [abs_pow,mul_assoc,exp_natCast_mul,← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hi _

theorem Pay.rpow (hf : Pay M x f) (hp : 0 ≤ p) :
    Pay M (p*x) (fun i => (f i)^p) := by
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨C^p,by positivity,?_⟩
  filter_upwards [h] with i hi
  have hh := rpow_le_rpow (abs_nonneg _) hi hp
  rw [mul_rpow hC.le (exp_pos _).le,← exp_mul,show x*M i*p = p*x*M i by ring] at hh
  exact (abs_rpow_le_abs_rpow _ _).trans hh

theorem Pay.finish (hf : Pay M x f) (hM : Tendsto M atTop atTop) (h : x < y) :
    ∀ᶠ i in atTop, f i ≤ exp (y*M i) := by
  obtain ⟨C,_,hc⟩ := hf
  filter_upwards [hc,(tendsto_exp_atTop.comp
    (hM.const_mul_atTop (sub_pos.mpr h))).eventually_ge_atTop C] with i hi hj
  change C ≤ exp ((y-x)*M i) at hj
  exact (le_abs_self _).trans (hi.trans ((mul_le_mul_of_nonneg_right hj (exp_pos _).le).trans_eq
    (by rw [← exp_add]; congr 1; ring)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward.Growth
end
