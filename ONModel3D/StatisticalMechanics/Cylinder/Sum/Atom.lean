module

public import ONModel3D.StatisticalMechanics.Cylinder.Sum.Tangent
public import ONModel3D.StatisticalMechanics.Cylinder.Sum.Pair
import Mathlib.Tactic

/-! Evaluate the limiting series for each coordinate of a real linear
test. The two conjugate entries contribute half of a normalized
oscillator each. The spatial constant has one entry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Temporal

open Reading (Full)
open Mehler (Label)
open Shape (wave omega)

variable {N : ℕ+} {S : Finset Label} {ρ m A : ℝ} {r R M : ℕ}

def powerWeight (ρ m A : ℝ) (r M : ℕ) (c : Full N S) (i : Fin N) (v : Slot S) (j : ℤ) :=
  ‖symbol m A r M c i v j‖ ^ 2 / (M:ℝ) * (m^2/ρ)

def modelTerm (ρ m A : ℝ) (r M : ℕ) (c : Full N S) (i : Fin N) (v : Slot S) (j : ℤ) :=
  if i = 0 then 0 else powerWeight ρ m A r M c i v j / wave M (j,spatial v)

theorem multiplier_sq (hA : 0 < A) (k : Label) : multiplier A k ^ 2 = omega k.val / A := by
  have hk := Mehler.omega_pos k.val
  rw [multiplier,div_pow,div_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by positivity)]
  field_simp

private theorem constant_term (hρ : 0 < ρ) (hm : 0 < m)
    (hr : 0 < r) (hR : 0 < R) (hM : r+R = 2*M) (A : ℝ) (c : Full N S) (i : Fin N) :
    (∑' j, modelTerm ρ m A r M c i none j) =
      if i = 0 then 0 else ZeroMode.joint ρ r R * c.1 i ^ 2 := by
  by_cases hi : i = 0
  · simp [modelTerm,hi]
  rw [ite_eq_right hi]
  have h : (∑' j, modelTerm ρ m A r M c i none j) =
      ((c.1 i)^2/ρ) * ((∑' j, ‖Sum.phase r M j - 1‖^2 / wave M (j,0)) / M) := by
    rw [← tsum_div_const,← tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [modelTerm,ite_eq_right hi,powerWeight,symbol,spatial,norm_mul,mul_pow,
      Complex.norm_real,Real.norm_eq_abs,sq_abs]
    have he : (c.1 i / m)^2 * m^2 = c.1 i ^ 2 := by
      rw [← mul_pow,div_mul_cancel₀ _ hm.ne']
    calc
      _ = ((c.1 i / m)^2 * m^2 / ρ) * (‖Sum.phase r M j - 1‖^2 / wave M (j,0) / M) := by ring
      _ = _ := by rw [he]
  rw [h,Sum.difference_sum hr hR hM hρ]
  field_simp

private theorem pair_term (hρ : 0 < ρ) (hA : 0 < A) (hrel : ρ*A = m^2)
    (hr : 0 < r) (hR : 0 < R) (hM : r+R = 2*M) (c : Full N S) (i : Fin N) (k : ↥S) :
    (∑ b : Bool, ∑' j, modelTerm ρ m A r M c i (some (k,b)) j) =
      pairValue r R k.val (c.2 k).1 (c.2 k).2 i := by
  by_cases hi : i = 0
  · simp [modelTerm,pairValue,hi]
  let x := coordinate (c.2 k).1 i
  let y := coordinate (c.2 k).2 i
  have h (b : Bool) : (∑' j, modelTerm ρ m A r M c i (some (k,b)) j) =
      omega k.val.val * ((∑' j, ‖x + Sum.phase r M j * y‖^2 / wave M (j,k.val.val.val)) / M) := by
    rw [← tsum_div_const,← tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [modelTerm,ite_eq_right hi,powerWeight,symbol,spatial,norm_mul,mul_pow,
      Complex.norm_real,Real.norm_eq_abs,sq_abs,multiplier_sq hA,← hrel,
      mul_div_cancel_left₀ _ hρ.ne']
    unfold x y
    field_simp
  rw [Fintype.sum_bool,h,h,← two_mul,← mul_assoc,Sum.pair_sum hr hR hM,pairValue,ite_eq_right hi]

theorem model_variance (hρ : 0 < ρ) (hm : 0 < m) (hA : 0 < A) (hrel : ρ*A = m^2)
    (hr : 0 < r) (hR : 0 < R) (hM : r+R = 2*M) (c : Full N S) :
    (∑ i, ∑ v : Slot S, ∑' j, modelTerm ρ m A r M c i v j) =
      Characteristic.variance ρ r R c := by
  simp only [Fintype.sum_option,Fintype.sum_prod_type,constant_term hρ hm hr hR hM,
    pair_term hρ hA hrel hr hR hM]
  rw [Finset.sum_add_distrib,constant_sum,Finset.sum_comm]
  simp only [pairValue_sum,Characteristic.variance]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Temporal
end
