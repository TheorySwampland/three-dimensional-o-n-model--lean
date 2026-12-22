module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Expectation

/-! Exchange the order of two chains inside a common window. The exact loss of a local reading is paid by the decrease of the exterior row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain

open MeasureTheory
open scoped ENNReal
open Sector
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Graph I E) {q r : I → ℝ} {a b x : I} {p n : I → ℕ} {S : Finset I}

variable {f : (I → ℝ) → ℝ} {T : (I → ℝ) → I → I → ℝ}

def mass (T : (I → ℝ) → I → I → ℝ) (D : Finset I) (q : I → ℝ) :=
  ∑ i ∈ D, ∑ j ∈ D, T q i j

def drop (q : I → ℝ) (a : I) (D : Finset I) (r : I → ℝ) :=
  row g q a D - row g r a D

def elapsed (q : I → ℝ) (Y : Finset I) (r : I → ℝ) :=
  ∑ x ∈ Y, (q x - r x)

omit [DecidableEq I] in
theorem continuous_drop (q : I → ℝ) (a : I) (D : Finset I) :
    Continuous (drop g q a D) := continuous_const.sub (continuous_row ..)

omit [DecidableEq I] [Fintype I] in
theorem continuous_elapsed (q : I → ℝ) (Y : Finset I) :
    Continuous (elapsed q Y) :=
  continuous_finsetSum _ fun x _ => continuous_const.sub (continuous_apply x)

omit [DecidableEq I] in
theorem row_nonneg (q : I → ℝ) (a : I) (D : Finset I) :
    0 ≤ row g q a D := Finset.sum_nonneg fun _ _ => response_nonneg ..

omit [DecidableEq I] in
theorem drop_bounds (h : r ≤ q) (a : I) (D : Finset I) :
    0 ≤ drop g q a D r ∧ drop g q a D r ≤ row g q a D :=
  ⟨sub_nonneg.mpr (Finset.sum_le_sum fun _ _ => response_mono g h _ _),
    sub_le_self _ (row_nonneg ..)⟩

theorem see_mul_right (a b : I) (q : I → ℝ) (c : ℝ) (F : (I → ℝ) → ℝ) :
    see g q a b (fun r => F r * c) = see g q a b F * c := integral_mul_const ..

theorem swap_reading (hq : 0 ≤ q) (a : I) (D : Finset I) (hf : Continuous f)
    (hc : ∀ i j, Continuous fun r => T r i j)
    (hs : ∀ i j, T q i j = see g q i j f)
    (h : ∀ b i j, see g q a b (fun r => T r i j) =
      see g q i j (fun r => f r * response g r a b)) :
    outer g q a D (fun r => mass T D q - mass T D r) =
      innerSum g q D (fun r => f r * drop g q a D r) := by
  have inner (b i j : I) :
      see g q a b (fun r => T q i j - T r i j) =
      see g q i j (fun r => f r * (response g q a b - response g r a b)) := by
    simp only [mul_sub]
    rw [see_sub g hq _ _ continuous_const (hc i j),see_const g hq,hs,h,
      see_sub g hq i j (F := fun r => f r * response g q a b)
        (H := fun r => f r * response g r a b) (hf.mul continuous_const) (hf.mul (continuous_response g a b)),
      see_mul_right,mul_comm]
  have he (b : I) : see g q a b (fun r => mass T D q - mass T D r) =
      ∑ i ∈ D, ∑ j ∈ D, see g q i j
        (fun r => f r * (response g q a b - response g r a b)) := by
    simp only [mass,← Finset.sum_sub_distrib]
    rw [see_sum g hq a b D (f := fun i r => ∑ j ∈ D, (T q i j - T r i j))
      (fun i => continuous_finsetSum _ fun j _ => continuous_const.sub (hc i j))]
    exact Finset.sum_congr rfl fun i _ => (see_sum g hq a b D
      (f := fun j r => T q i j - T r i j) (fun j => continuous_const.sub (hc i j))).trans
      (Finset.sum_congr rfl fun j _ => inner b i j)
  simp only [outer,he,innerSum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [drop,row,← Finset.sum_sub_distrib,Finset.mul_sum]
  exact (see_sum g hq i j D (f := fun b r => f r * (response g q a b - response g r a b))
    (fun b => hf.mul (continuous_const.sub (continuous_response ..)))).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
end
