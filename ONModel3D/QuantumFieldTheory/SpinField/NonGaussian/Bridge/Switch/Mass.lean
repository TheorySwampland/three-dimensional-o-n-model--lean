module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch.Expansion

/-! The positive linear functional on pairs of orientation counts
from `switch/identity.md`, (1). We track the sum only for functions whose
convergence is proved. The vacuum factor is the square of the physical
partition function and does not depend on the two external charges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch

open StatisticalMechanics.PhaseDiagram XY

variable {I E : Type} [Fintype I] [Fintype E] {g : Graph I E} {J : E → ℝ}
  {F G : List (I × I) → ℝ} {s t : ℝ}

omit [Fintype I] in
theorem layer_mono (g : Graph I E) (hJ : ∀ e, 0 ≤ J e) (h : ∀ l, F l ≤ G l)
    (n : ℕ) (l : List (I × I)) : layer g J F n l ≤ layer g J G n l := by
  induction n generalizing l with
  | zero => exact h l
  | succ n ih =>
    rw [layer,layer]
    exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (ih _) (mul_nonneg zero_le_two (hJ e))

omit [Fintype I] in
theorem layer_add (g : Graph I E) (J : E → ℝ) (F G : List (I × I) → ℝ)
    (n : ℕ) (l : List (I × I)) :
    layer g J (fun k => F k + G k) n l = layer g J F n l + layer g J G n l := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rw [layer,layer,layer]
    simp only [ih,mul_add,Finset.sum_add_distrib]

omit [Fintype I] in
theorem layer_const_mul (g : Graph I E) (J : E → ℝ) (c : ℝ) (F : List (I × I) → ℝ)
    (n : ℕ) (l : List (I × I)) :
    layer g J (fun k => c * F k) n l = c * layer g J F n l := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rw [layer,layer,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [ih,mul_left_comm]

/-- Value of a convergent sum over the common multiplicities of two copies. -/
def Mass (g : Graph I E) (J : E → ℝ) (F : List (I × I) → ℝ) (s : ℝ) : Prop :=
  HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ * layer g J F n [] / partition g.charge J 1 ^ 2) s

theorem Mass.mono (hf : Mass g J F s) (hg : Mass g J G t) (hJ : ∀ e, 0 ≤ J e)
    (h : ∀ l, F l ≤ G l) : s ≤ t :=
  hasSum_le (fun n => div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (layer_mono g hJ h n []) (by positivity)) (sq_nonneg _)) hf hg

theorem Mass.add (hf : Mass g J F s) (hg : Mass g J G t) :
    Mass g J (fun l => F l + G l) (s + t) := by
  unfold Mass at *
  simpa only [layer_add,mul_add,add_div] using hf.add hg

theorem Mass.const_mul (hf : Mass g J F s) (c : ℝ) :
    Mass g J (fun l => c * F l) (c * s) := by
  unfold Mass at *
  simp only [layer_const_mul,mul_left_comm _ c,mul_div_assoc]
  simpa only [mul_div_assoc] using hf.mul_left c

theorem Mass.congr (hf : Mass g J F s) (h : ∀ l, F l = G l) : Mass g J G s :=
  funext h ▸ hf

theorem Mass.fourier_product (g : Graph I E) (hJ : ∀ e, 0 ≤ J e) (p r : Charge I) :
    Mass g J (fun l => orient l (p*r) * orient l (p/r))
      (fourier g.charge J p * fourier g.charge J r) := by
  have he (l : List (I × I)) : orient l (p/r) = orient l (r/p) := by
    rw [← orient_inv,inv_div]
  unfold Mass
  simp only [he,fourier,div_mul_div_comm,← sq]
  exact (hasSum_coefficient_product g J hJ p r).div_const _

theorem Mass.fourier_single (g : Graph I E) (hJ : ∀ e, 0 ≤ J e) (p : Charge I) :
    Mass g J (fun l => orient l p ^ 2) (fourier g.charge J p) := by
  simpa only [mul_one,div_one,fourier_one,sq] using Mass.fourier_product g hJ p 1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch
end
