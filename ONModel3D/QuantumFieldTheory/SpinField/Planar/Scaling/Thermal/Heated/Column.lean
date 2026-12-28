module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Width

/-! The unnormalized short-distance test uses the physical width of
the inner group. Passing to the two columns of the local hierarchy
requires a different constant in each column, but does not change
the roots or the contraction ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated

open Heat Heat.Geometry Heat.Dyadic
open Critical.Interaction (radius)
open QFTInfra.Foundation (Config)

theorem price_append (r v : List ℝ) : price (r ++ v) = price r * price v := by
  induction r with
  | nil => simp [price]
  | cons a r ih => rw [List.cons_append,price,price,ih,mul_right_comm]

theorem rescale {r : List ℝ} {f g : ℕ → ℝ} {q c D : ℝ}
    (hr : Stable r) (hf : Remainder r f D q) (hc : 0 ≤ c)
    (hg : ∀ j, g j = c * f j) : Remainder r g (c * D) q := by
  obtain ⟨w,_,_,hw⟩ := coefficients hr
  have he (j : ℕ) : eliminate r g j = c * eliminate r f j := by
    rw [hw,hw,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [hg,mul_left_comm]
  intro j
  rw [he,he,← mul_sub,abs_mul,abs_of_nonneg hc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf j) hc

namespace Table

variable {N k : ℕ} {s w Δ κ D q : ℝ} {x : Table N s}
    {A : Finset (Fin (2*x.n))} {i : Fin (2*x.n)} {P : FieldLaw 2} {r : List ℝ}

/-- The underlying four- or higher-point magnetic product before
division by the expectation of the external dipole. -/
def paired (x : Table N s) (P : FieldLaw 2) (y : Config 2 (2*x.n)) : ℝ :=
  Sign.product P (Sign.neutral x.n) (Fin.cons x.left (Fin.cons x.right y))

def denominator (x : Table N s) (P : FieldLaw 2) : ℝ :=
  Reheat.profile P (radius (x.left-x.right))

def raw (x : Table N s) (A : Finset (Fin (2*x.n))) (i : Fin (2*x.n)) (k : ℕ)
    (Δ w : ℝ) (f : Config 2 (2*x.n) → ℝ) (j : ℕ) : ℝ :=
  (dilation k j * w) ^ (Δ * A.card) * f (enlarge x.x A i (dilation k j))

def multiplier (x : Table N s) (A : Finset (Fin (2*x.n))) (Δ κ w : ℝ) : ℝ :=
  weight x.d κ / w ^ (Δ * A.card)

theorem multiplier_pos (x : Table N s) (A : Finset (Fin (2*x.n))) (Δ κ : ℝ)
    (hw : 0 < w) : 0 < x.multiplier A Δ κ w :=
  div_pos (weight_pos x.factors κ) (Real.rpow_pos_of_pos hw _)

theorem normalize (x : Table N s) (A : Finset (Fin (2*x.n))) (i : Fin (2*x.n)) (k : ℕ)
    (Δ κ : ℝ) (hw : 0 < w) (f : Config 2 (2*x.n) → ℝ) (j : ℕ) :
    x.column A i k Δ κ f j = x.multiplier A Δ κ w * x.raw A i k Δ w f j := by
  simp only [column,multiplier,raw,Real.mul_rpow (dilation_pos k j).le hw.le]
  have hp := Real.rpow_pos_of_pos hw (Δ * A.card)
  field_simp

theorem plain_remainder (hr : Stable r) (hw : 0 < w)
    (hf : Remainder r (x.raw A i k Δ w (x.plain P)) D q) :
    Remainder r (x.column A i k Δ κ (x.plain P)) (x.multiplier A Δ κ w * D) q :=
  rescale hr hf (x.multiplier_pos A Δ κ hw).le (x.normalize A i k Δ κ hw _)

theorem marked_remainder (hr : Stable r) (hw : 0 < w) (hz : 0 < x.denominator P)
    (hf : Remainder r (x.raw A i k Δ w (x.paired P)) D q) :
    Remainder r (x.column A i k Δ κ (x.marked P))
      (x.multiplier A Δ κ w / x.denominator P * D) q := by
  refine rescale hr hf (div_pos (x.multiplier_pos A Δ κ hw) hz).le fun j => ?_
  rw [x.normalize A i k Δ κ hw]
  simp only [raw,marked,paired,denominator]
  ring

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated
