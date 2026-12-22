module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Insertion.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.TimeOrder

/-! Retain the strict exponent below two in the inverse spacing. The squared logarithm controls the dependence on the number of slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Insertion

open Filter MeasureTheory QFTInfra.Foundation Spatial
open Critical.Rotation (Positive Spaced Start prepend mirrorPair chainLabels)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS (insertionPointCenters)
open Half (Side Space gram axis)
open scoped ComplexConjugate Topology InnerProductSpace
variable {α : Type*} {f : Filter α} {v : α → ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ} {k l : ℕ}
    {i : Fin 3} {x : Config 2 k} {y : Config 2 l} {t : ℝ}

open Long.Profile (gain gain_lt gain_gt)
open Real (log exp)
variable {C r : ℝ}

def price (C η r : ℝ) := 144*(1+C) * r ^ (-gain η)

theorem price_one (hC : 0 < C) (hη : η < 1/8) (hr : 0 < r) (hr' : r ≤ 1) :
    1 ≤ price C η r := by
  rw [price,Real.rpow_neg hr.le]
  refine one_le_mul_of_one_le_of_one_le (by linarith) ?_
  exact one_le_inv₀ (by positivity) |>.mpr (Real.rpow_le_one hr.le hr'
    ((by norm_num : (0:ℝ) ≤ 3/2).trans (gain_gt hη).le))

theorem height_pair (k : ℕ) :
    Scale.height (k+k) ≤ 3 * log (exp 1 + k) := by
  have h := Critical.Rotation.log_length_ge k
  have hh : ((k+k:ℕ):ℝ)+1 ≤ 2 * (exp 1 + k) := by
    push_cast
    linarith only [Real.add_one_le_exp 1]
  have ht := Real.log_le_log (by positivity) hh
  rw [Real.log_mul (by norm_num) (by positivity)] at ht
  unfold Scale.height
  linarith only [h,ht,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem cost_le (hC : 0 < C) (hη : 0 < η) (hr : 0 < r) (k : ℕ) :
    C * (2*Scale.height (k+k)/(r/2))^(gain η) ≤
      price C η r * log (exp 1 + k)^2 := by
  have hl := Scale.height_one (k+k)
  have hL := Critical.Rotation.log_length_ge k
  have he : 1 ≤ 4 * Scale.height (k+k) := by linarith
  rw [show 2*Scale.height (k+k)/(r/2) = (4*Scale.height (k+k))*r⁻¹ by ring,
    Real.mul_rpow (by linarith) (by positivity),Real.inv_rpow hr.le,price,Real.rpow_neg hr.le]
  have hp : (4*Scale.height (k+k))^(gain η) ≤ (12*log (exp 1 + k))^2 := by
    apply (Real.rpow_le_rpow_of_exponent_le he (gain_lt hη).le).trans
    rw [Real.rpow_two]
    exact pow_le_pow_left₀ (by linarith) (by linarith [height_pair k]) _
  refine (mul_le_mul (show C ≤ 1+C by linarith)
    (mul_le_mul_of_nonneg_right hp (by positivity)) (by positivity) (by positivity)).trans_eq ?_
  ring

theorem scale_le {B D : ℝ} (hB : 1 ≤ B) (hD : 0 ≤ D) (hd : D ≤ B) (a : Fin k → Label) :
    scale a (Real.sqrt D) D ≤ B^k := by
  have he : Real.sqrt D ≤ B := Real.sqrt_le_iff.mpr ⟨by linarith,hd.trans (le_self_pow₀ hB (by decide))⟩
  have hu (j : Fin k) : Label.unit (Real.sqrt D) D (a j) ≤ B := by
    cases a j <;> first | exact he | exact hd
  simpa only [scale,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    (Finset.prod_le_prod₀ (s := Finset.univ)
      (f := fun j => Label.unit (Real.sqrt D) D (a j)) (g := fun _ => B)
      (fun j _ => by cases a j <;> first | exact Real.sqrt_nonneg D | exact hD)
      (fun j _ => hu j))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Insertion
end
