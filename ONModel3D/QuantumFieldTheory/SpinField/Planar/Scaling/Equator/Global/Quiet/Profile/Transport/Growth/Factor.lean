module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Growth.Pay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The radii are exact positive multiples of exponentials. Their powers,
including negative powers, can be priced without a lower-bound hypothesis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward.Growth

open Filter Real Set
open scoped Topology

variable {M T f g : ℕ → ℝ} {x y z K p q r : ℝ}

def Factor (M : ℕ → ℝ) (x : ℝ) (f : ℕ → ℝ) :=
  ∃ c > (0:ℝ), ∀ i, f i = c*exp (x*M i)

theorem pure (M : ℕ → ℝ) (x : ℝ) : Factor M x (fun i => exp (x*M i)) :=
  ⟨1,one_pos,fun _ => (one_mul _).symm⟩

theorem negative (M : ℕ → ℝ) (x : ℝ) : Factor M (-x) (fun i => exp (-(x*M i))) :=
  ⟨1,one_pos,fun _ => by rw [neg_mul,one_mul]⟩

namespace Factor

theorem pay (h : Factor M x f) : Pay M x f := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,.of_forall fun i => by rw [h,abs_of_pos (by positivity)]⟩

theorem positive (h : Factor M x f) (i : ℕ) : 0 < f i := by
  obtain ⟨C,hC,h⟩ := h
  exact (h i).symm ▸ mul_pos hC (exp_pos _)

theorem left (h : Factor M x f) (hk : 0 < K) : Factor M x (fun i => K*f i) := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨K*C,by positivity,fun i => by dsimp only; rw [h,mul_assoc]⟩

theorem div_const (h : Factor M x f) (hk : 0 < K) : Factor M x (fun i => f i/K) := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C/K,by positivity,fun i => by dsimp only; rw [h,div_mul_eq_mul_div]⟩

theorem div (hf : Factor M x f) (hg : Factor M y g) :
    Factor M (x-y) (fun i => f i/g i) := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨D,hD,k⟩ := hg
  exact ⟨C/D,by positivity,fun i => by dsimp only; rw [h,k,sub_mul,exp_sub,div_mul_div_comm]⟩

theorem inv (h : Factor M x f) : Factor M (-x) (fun i => (f i)⁻¹) := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C⁻¹,by positivity,fun i => by dsimp only; rw [h,neg_mul,exp_neg,mul_inv]⟩

theorem rpow (h : Factor M x f) (p : ℝ) : Factor M (p*x) (fun i => (f i)^p) := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C^p,by positivity,fun i => by
    dsimp only
    rw [h,mul_rpow hC.le (exp_pos _).le,← exp_mul,show x*M i*p = p*x*M i by ring]⟩

theorem pow (h : Factor M x f) (n : ℕ) : Factor M (n*x) (fun i => (f i)^n) := by
  simpa only [rpow_natCast] using h.rpow n

theorem sooner (hf : Factor M x f) (hg : Factor M y g) (hM : Tendsto M atTop atTop)
    (hh : x < y) : ∀ᶠ i in atTop, f i ≤ g i := by
  have he := (hf.div hg).pay.finish hM (by linarith only [hh] : x-y < 0)
  filter_upwards [he] with i hi
  rw [zero_mul,exp_zero] at hi
  exact (div_le_one (hg.positive i)).mp hi

end Factor

theorem Pay.div (hf : Pay M x f) (hg : Factor M y g) :
    Pay M (x-y) (fun i => f i / g i) := by
  simpa only [div_eq_mul_inv,sub_eq_add_neg] using hf.mul hg.inv.pay

theorem Pay.inv_scale (hf : Pay M x f) (hg : Factor M y g) (K : ℝ) :
    Pay M (x-y) (fun i => f i * (K/g i)) := by
  simpa only [mul_div_assoc] using (hf.right K).div hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward.Growth
end
