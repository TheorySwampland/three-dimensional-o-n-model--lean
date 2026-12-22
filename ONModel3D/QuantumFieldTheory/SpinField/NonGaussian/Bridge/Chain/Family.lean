module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Label

/-! Ordered positive and negative labels in a common nonnegative magnetic window. Dividing the balanced moment by the number of pairings leaves the mass of one specified pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain

open MeasureTheory
open scoped ENNReal
open Sector
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Graph I E) {q r : I → ℝ} {a b x : I} {p n : I → ℕ} {S : Finset I}

variable {w : I → ℝ}

def raw (w : I → ℝ) (k : ℕ) (q : I → ℝ) :=
  labelSum w k fun p => labelSum w k (Sector.residual g q p)

def carry (w : I → ℝ) (k : ℕ) (a : I) (q : I → ℝ) :=
  labelSum w k fun p => labelSum w (k+1) (Sector.residual g q (p+Pi.single a 1))

def family (w : I → ℝ) (k : ℕ) (q : I → ℝ) := raw g w k q / k.factorial

def spread (w : I → ℝ) (q : I → ℝ) (a : I) :=
  ∑ b, w b * response g q a b

def variance (w : I → ℝ) (q : I → ℝ) := ∑ a, w a * spread g w q a

theorem raw_nonneg (hw : 0 ≤ w) (k : ℕ) (q : I → ℝ) :
    0 ≤ raw g w k q :=
  labelSum_nonneg hw _ fun _ => labelSum_nonneg hw _ fun _ => residual_nonneg ..

theorem raw_mono (hw : 0 ≤ w) (k : ℕ) (h : r ≤ q) :
    raw g w k r ≤ raw g w k q :=
  labelSum_mono hw _ fun _ => labelSum_mono hw _ fun _ => residual_mono _ h _ _

theorem raw_succ (w : I → ℝ) (k : ℕ) (q : I → ℝ) :
    raw g w (k+1) q = ∑ a, w a * carry g w k a q := rfl

theorem continuous_raw (w : I → ℝ) (k : ℕ) : Continuous (raw g w k) :=
  continuous_labelSum w k (F := fun p q => labelSum w k (Sector.residual g q p))
    (fun p => continuous_labelSum w k (F := fun n q => Sector.residual g q p n)
      (fun _ => continuous_residual ..))

theorem family_zero (w : I → ℝ) (q : I → ℝ) : family g w 0 q = 1 := by
  simp [family,raw,residual_zero]

theorem carry_zero (w : I → ℝ) (a : I) (q : I → ℝ) : carry g w 0 a q = spread g w q a := by
  simp only [carry,labelSum_zero,zero_add,labelSum_one,spread,residual_single]

theorem family_one (w : I → ℝ) (q : I → ℝ) : family g w 1 q = variance g w q := by
  simp only [family,raw_succ,carry_zero,variance,Nat.factorial_one,Nat.cast_one,div_one]

theorem family_nonneg (hw : 0 ≤ w) (k : ℕ) (q : I → ℝ) :
    0 ≤ family g w k q := div_nonneg (raw_nonneg g hw k q) (by positivity)

theorem family_mono (hw : 0 ≤ w) (k : ℕ) (h : r ≤ q) :
    family g w k r ≤ family g w k q := div_le_div_of_nonneg_right (raw_mono g hw k h) (by positivity)

theorem continuous_family (w : I → ℝ) (k : ℕ) : Continuous (family g w k) :=
  (continuous_raw g w k).div_const _

omit [DecidableEq I]
theorem spread_nonneg (hw : 0 ≤ w) (q : I → ℝ) (a : I) :
    0 ≤ spread g w q a := Finset.sum_nonneg fun b _ => mul_nonneg (hw b) (response_nonneg ..)

theorem variance_nonneg (hw : 0 ≤ w) (q : I → ℝ) :
    0 ≤ variance g w q := Finset.sum_nonneg fun a _ => mul_nonneg (hw a) (spread_nonneg g hw ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
end
