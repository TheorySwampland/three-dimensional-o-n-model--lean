module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Compare.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Compare.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Price the difference of the two predictions at a large stopping
radius. The constant is uniform in the observed layer, the number of
earlier stops, the insertion and the order of differentiation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Quick

open Finset Real PowerSeries WordJet TreeJet
open scoped Classical

def rate (l : ℕ) (D : ℝ) := 2*((l:ℝ)+1)*(6*|D|)^l

def price (l : ℕ) (Z D : ℝ) := |Z| * rate l D

theorem rate_nonneg (l : ℕ) (D : ℝ) : 0 ≤ rate l D := by
  unfold rate
  positivity

theorem price_nonneg (l : ℕ) (Z D : ℝ) : 0 ≤ price l Z D :=
  mul_nonneg (abs_nonneg _) (rate_nonneg ..)

variable {n l k j : ℕ} {χ η D M σ r E : ℝ}

theorem priced (hn : n ≤ l) (hD : 1 ≤ D) (hh : χ ≤ 1)
    (he : 0 ≤ E) (hη : 0 ≤ η) (hM : 0 ≤ M) :
    ((1+χ)*((n:ℝ)*E*(6*D)^n)+2*η*(6*D)^n)*M ≤ rate l D*(E+η)*M := by
  have ha : 1 ≤ 6*D := by linarith only [hD]
  have hb := pow_le_pow_right₀ ha hn
  have hf : (n:ℝ) ≤ l := Nat.cast_le.mpr hn
  have hm : (l:ℝ)*E+η ≤ ((l:ℝ)+1)*(E+η) := by
    linarith only [he,mul_nonneg (Nat.cast_nonneg (α := ℝ) l) hη]
  have hw : 1+χ ≤ 2 := by linarith only [hh]
  rw [rate,abs_of_nonneg (zero_le_one.trans hD)]
  refine mul_le_mul_of_nonneg_right ?_ hM
  calc
    _ ≤ 2*((l:ℝ)*E*(6*D)^l)+2*η*(6*D)^l := add_le_add
      (mul_le_mul hw (mul_le_mul (mul_le_mul_of_nonneg_right hf he) hb
        (by positivity) (by positivity)) (by positivity) (by norm_num))
      (mul_le_mul_of_nonneg_left hb (by positivity))
    _ = 2*((l:ℝ)*E+η)*(6*D)^l := by ring
    _ ≤ 2*(((l:ℝ)+1)*(E+η))*(6*D)^l :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num)) (by positivity)
    _ = _ := by ring

variable {Ω I : Type} [Fintype Ω] [Fintype I] (Q : Model Ω)
    (T : Kernel Ω I)

theorem reverse_fare (hσ : 0 < σ) (f g : I → Direction)
    (h : (∑ o, Q.charge T o * testNorm k 1 (f o - g o)^(0+1)) ≤ E) :
    Q.fare T k (Arm.test σ k j) (g-f) ≤ E := by
  simp only [zero_add,pow_one] at h
  refine le_trans (sum_le_sum fun o _ => mul_le_mul_of_nonneg_left ?_ (Q.charge_nonneg T o)) h
  rw [Pi.sub_apply,← neg_sub,map_neg_eq_map]
  exact norm_scale (exp_pos _).le (TreeJet.test_le hσ k j) k _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Quick
end
